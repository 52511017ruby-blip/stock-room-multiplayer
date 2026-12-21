'use strict';
/* 多人連線模擬操盤室 — 伺服器（權威式：價格、成交、帳戶全部由伺服器計算）
   啟動：ADMIN_PASSWORD=你的密碼 node server.js
   玩家：http://主機:PORT/        管理後台：http://主機:PORT/admin.html */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = +process.env.PORT || 3000;
const ADMIN_PW = process.env.ADMIN_PASSWORD || crypto.randomBytes(4).toString('hex');
const DATA_FILE = process.env.DATA_FILE || path.join(__dirname, 'data', 'state.json');
const KV_URL = process.env.UPSTASH_REDIS_REST_URL || '';
const KV_TOKEN = process.env.UPSTASH_REDIS_REST_TOKEN || '';
async function kv(cmd) { const r = await fetch(KV_URL, { method: 'POST', headers: { Authorization: 'Bearer ' + KV_TOKEN, 'Content-Type': 'application/json' }, body: JSON.stringify(cmd) }); const j = await r.json(); if (j.error) throw new Error(j.error); return j.result; }
const PUBLIC_DIR = path.join(__dirname, 'public');
const CFG = {
  startCash: +process.env.START_CASH || 10000000, // 玩家起始資金
  tickMs: +process.env.TICK_MS || 2000,           // 每個時段幾毫秒
  dayTicks: +process.env.DAY_TICKS || 150,        // 幾個時段算一個交易日（換日時重設漲跌停基準）
  maxPlayers: +process.env.MAX_PLAYERS || 300,
  fee: 0.001425, tax: 0.003, shortMargin: 0.9, histLen: 150, volMult: 1,
  maxLots: 1000000, maxPerIp: +process.env.MAX_PER_IP || 8,
  tierX: [3, 10, 50] // 總資產達起始資金的幾倍 → 中實戶 / 大戶 / 主力
};
const TIER_NAMES = ['散戶', '中實戶', '大戶', '主力'];
const tierOf = pl => { const r = equity(pl) / (pl.start || CFG.startCash); let t = 0; CFG.tierX.forEach((x, i) => { if (r >= x) t = i + 1; }); return t; };
const MAX_BUILDS = 3, MAX_GUARDS = 3;

/* ---------------- 工具 ---------------- */
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
const gauss = () => { let u = 0; for (let i = 0; i < 6; i++) u += Math.random(); return (u - 3) / 0.7071; }; // 近似常態 σ≈1
const tickSize = p => p < 10 ? 0.01 : p < 50 ? 0.05 : p < 100 ? 0.1 : p < 500 ? 0.5 : p < 1000 ? 1 : 5;
const rt = p => { const t = tickSize(p); return +(Math.round(p / t) * t).toFixed(2); };
const money = n => Math.round(n);
const ipHash = ip => crypto.createHash('sha1').update(String(ip) + 'salt').digest('hex').slice(0, 10);
const feeOf = v => Math.max(20, Math.round(v * CFG.fee));

/* ---------------- 市場資料 ---------------- */
const STOCK_DEF = [
  // [名稱, 類股, 價格, 波動(每時段)]
  ['京元測試', '電子', 118, 0.0018], ['世芯科技', '電子', 1850, 0.0022], ['南方封測', '電子', 35, 0.0016],
  ['緯昇雲端', '電子', 240, 0.0020], ['大成電子', '電子', 62, 0.0015], ['富恆金控', '金融', 72, 0.0010],
  ['兆信銀行', '金融', 35, 0.0009], ['臺灣商銀', '金融', 15, 0.0008], ['國安金控', '金融', 28, 0.0009],
  ['永安航運', '航運', 95, 0.0024], ['陽昇海運', '航運', 48, 0.0022], ['合一新藥', '生技', 74, 0.0026],
  ['藥合生醫', '生技', 130, 0.0025], ['康立生技', '生技', 26, 0.0028], ['台聚塑膠', '傳產', 48, 0.0013],
  ['東亞鋼鐵', '傳產', 22, 0.0014], ['佳泰乳品', '傳產', 61, 0.0011], ['裕成汽車', '傳產', 38, 0.0014],
  ['華國地產', '營建', 76, 0.0017], ['興華建設', '營建', 54, 0.0018]
];
const SECTORS = [...new Set(STOCK_DEF.map(d => d[1]))];

let stocks = [];
let M = { mkt: 0, sec: {} };
let state = { day: 1, tickNo: 0, dayTick: 0, paused: false };
let players = {};    // token -> player
let banned = { tokens: {}, ips: {} };
let newsLog = [];    // {id,time,text,kind,sid}
let newsSeq = 0;

function mkStock(i) {
  const d = STOCK_DEF[i], p = d[2];
  const liq = clamp(Math.round(1.6e7 / (p * 1000)), 12, 600);
  return {
    id: i, name: d[0], sec: d[1], p, prev: p, p0: p, fv: p, vol: d[3], liq,
    lu: rt(p * 1.1), ld: rt(p * 0.9), mom: 0, news: [], hist: [p], queue: [], force: null, bk: null, vtick: 0, sus: 0, watch: 0, disp: 0
  };
}
function initMarket() {
  stocks = STOCK_DEF.map((_, i) => mkStock(i));
  M = { mkt: 0, sec: {} };
  SECTORS.forEach(s => { M.sec[s] = 0; });
  stocks.forEach(buildBook);
}

/* 五檔：賣盤 p+1..p+5 檔，買盤 p..p-4 檔；漲停無賣盤、跌停無買盤 */
function buildBook(s) {
  const ts = tickSize(s.p), a = [], b = [];
  const lockUp = s.p >= s.lu, lockDn = s.p <= s.ld;
  for (let i = 1; i <= 5; i++) {
    const pr = +(s.p + ts * i).toFixed(2);
    if (pr <= s.lu && !lockUp) a.push({ p: pr, q: Math.max(1, Math.round(s.liq * (0.55 + Math.random() * 0.9) * (1.15 - 0.1 * i))) });
  }
  for (let i = 0; i < 5; i++) {
    const pr = +(s.p - ts * i).toFixed(2);
    if (pr >= s.ld && !lockDn) b.push({ p: pr, q: Math.max(1, Math.round(s.liq * (0.55 + Math.random() * 0.9) * (1.15 - 0.1 * i))) });
  }
  const queued = s.queue.reduce((x, o) => x + o.left, 0);
  if (lockUp) { b.length = 0; b.push({ p: s.p, q: Math.round(s.liq * 3) + (s.queue.length && s.queue[0].side === 'buy' ? queued : 0) }); }
  if (lockDn) { a.length = 0; a.push({ p: s.p, q: Math.round(s.liq * 3) + (s.queue.length && s.queue[0].side === 'sell' ? queued : 0) }); }
  s.bk = { a, b };
}

/* 市價單掃檔（只模擬，不改狀態）：回傳 {filled, value, last, left, hitLimit} */
function plan(s, side, n) {
  let left = n, value = 0, last = s.p, hit = false;
  const lvls = side === 'buy' ? s.bk.a : s.bk.b;
  for (let i = 0; i < lvls.length && left > 0; i++) {
    const f = Math.min(left, lvls[i].q);
    value += f * lvls[i].p * 1000; left -= f; last = lvls[i].p;
  }
  // 五檔吃完後繼續往更深的價位掃（每檔量較少），直到漲停／跌停
  if (left > 0) {
    let pr = last, deepQ = Math.max(1, Math.round(s.liq * 0.4));
    for (let g = 0; g < 400 && left > 0; g++) {
      const ts = tickSize(pr);
      const np = +(pr + (side === 'buy' ? ts : -ts)).toFixed(2);
      if (side === 'buy' ? np > s.lu : np < s.ld) { hit = true; break; }
      pr = np;
      const f = Math.min(left, deepQ);
      value += f * pr * 1000; left -= f; last = pr;
    }
    if (left > 0 && !hit) hit = true;
  }
  if (lvls.length === 0) hit = true; // 已鎖板
  return { filled: n - left, value, last, left, hitLimit: hit, avg: n - left > 0 ? value / (n - left) / 1000 : 0 };
}

function newPlayer(name, ip) {
  return {
    pid: crypto.randomBytes(3).toString('hex'), name, cash: CFG.startCash, pos: {}, joined: Date.now(), last: Date.now(),
    iph: ipHash(ip), trades: 0, start: CFG.startCash, tier: 0, builds: [], guards: []
  };
}
const posOf = (pl, sid) => pl.pos[sid] || (pl.pos[sid] = { q: 0, c: 0, sh: 0, shp: 0, shm: 0 });
function equity(pl) {
  let e = pl.cash;
  for (const sid in pl.pos) {
    const o = pl.pos[sid], p = stocks[sid].p;
    e += o.q * 1000 * p;
    if (o.sh > 0) e += o.shm + (o.shp - p) * o.sh * 1000;
  }
  return e;
}

/* ---------------- 下單 ---------------- */
function applyFill(pl, s, side, filled, value) {
  // side：buy / sell / short / cover。value=成交金額（元）
  const o = posOf(pl, s.id), avg = value / (filled * 1000);
  if (side === 'buy') {
    const fee = feeOf(value);
    o.c = (o.c * o.q + avg * filled) / (o.q + filled); o.q += filled; pl.cash -= value + fee;
  } else if (side === 'sell') {
    const fee = feeOf(value), tax = Math.round(value * CFG.tax);
    o.q -= filled; pl.cash += value - fee - tax; if (o.q === 0) o.c = 0;
  } else if (side === 'short') {
    const fee = feeOf(value), tax = Math.round(value * CFG.tax), margin = Math.round(value * CFG.shortMargin);
    o.shp = (o.shp * o.sh + avg * filled) / (o.sh + filled); o.sh += filled; o.shm += margin; pl.cash -= margin + fee + tax;
  } else if (side === 'cover') {
    const fee = feeOf(value), rel = o.shm * (filled / o.sh), pnl = (o.shp - avg) * filled * 1000;
    o.sh -= filled; o.shm -= rel; pl.cash += rel + pnl - fee;
    if (o.sh === 0) { o.shp = 0; o.shm = 0; }
  }
  pl.trades++;
}

function afterTrade(s, oldP, byPlayer) {
  const ch = s.p / oldP - 1;
  if (byPlayer) s.sus += Math.abs(ch) * 100;
  s.mom = clamp(s.mom + ch * 0.35, -0.03, 0.03);
  s.hist[s.hist.length - 1] = s.p;
  buildBook(s);
}

function placeOrder(pl, sid, side, lots) {
  const s = stocks[sid];
  if (!s) return { ok: false, msg: '沒有這檔股票' };
  if (!['buy', 'sell', 'short', 'cover'].includes(side)) return { ok: false, msg: '不支援的委託' };
  lots = Math.floor(+lots);
  if (!(lots >= 1) || lots > CFG.maxLots) return { ok: false, msg: '張數要在 1～' + CFG.maxLots + ' 之間' };
  const o = posOf(pl, sid);
  if (side === 'sell' && o.q < lots) return { ok: false, msg: '你只持有 ' + o.q + ' 張，賣不了 ' + lots + ' 張' };
  if (side === 'cover' && o.sh < lots) return { ok: false, msg: '你只放空 ' + o.sh + ' 張，回補不了 ' + lots + ' 張' };
  if (s.force) return { ok: false, msg: '這檔股票目前被管理員鎖定，無法成交' };
  if (s.disp > 0) { const cap = Math.max(5, Math.round(s.liq * 0.3)); if (lots > cap) return { ok: false, msg: s.name + ' 被列為處置股票，單筆委託上限 ' + cap + ' 張（剩 ' + s.disp + ' 個時段）' }; }
  const dir = (side === 'buy' || side === 'cover') ? 'buy' : 'sell';
  let n = lots, pr = plan(s, dir, n);
  if (pr.filled === 0 && !pr.hitLimit) return { ok: false, msg: '沒有可成交的量' };
  // 資金檢查：買進 / 放空要有足夠現金，不夠就縮減張數
  const need = (p) => {
    if (side === 'buy') return p.value + feeOf(p.value);
    if (side === 'short') return Math.round(p.value * CFG.shortMargin) + feeOf(p.value) + Math.round(p.value * CFG.tax);
    return 0;
  };
  if ((side === 'buy' || side === 'short') && need(pr) > pl.cash) {
    let lo = 0, hi = n;
    while (lo < hi) { const mid = Math.ceil((lo + hi) / 2); if (need(plan(s, dir, mid)) <= pl.cash) lo = mid; else hi = mid - 1; }
    if (lo < 1) return { ok: false, msg: '現金不足' };
    n = lo; pr = plan(s, dir, n);
  }
  if (pr.filled === 0 && !pr.hitLimit) return { ok: false, msg: '沒有可成交的量' };
  const oldP = s.p;
  let msg = '';
  if (pr.filled > 0) {
    applyFill(pl, s, side, pr.filled, pr.value);
    s.p = pr.last; s.vtick += pr.filled;
    msg = (side === 'buy' ? '買進' : side === 'sell' ? '賣出' : side === 'short' ? '放空' : '回補') + ' ' + s.name + ' ' + pr.filled + ' 張，均價 ' + pr.avg.toFixed(2);
    if (n < lots) msg += '（資金只夠 ' + n + ' 張）';
    if (pr.left > 0 && !pr.hitLimit) msg += '，剩下 ' + pr.left + ' 張沒成交';
  }
  // 吃光掛單並鎖板：剩下的單改在漲跌停價排隊（成交由對手盤逐步消化）
  if (pr.hitLimit && pr.left > 0) {
    const lock = dir === 'buy' ? s.lu : s.ld;
    if (s.p !== lock) s.p = lock;
    s.queue.push({ pl, side, dir, left: pr.left });
    msg += (msg ? '；' : '') + s.name + (dir === 'buy' ? ' 漲停' : ' 跌停') + '，剩 ' + pr.left + ' 張在 ' + lock + ' 排隊';
  }
  afterTrade(s, oldP, true);
  if (Math.abs(s.p / oldP - 1) >= 0.03) pushNews(s.name + ' 遭大額' + (dir === 'buy' ? '買單' : '賣單') + '衝擊，股價 ' + (s.p > oldP ? '急漲' : '急跌') + ' ' + Math.abs((s.p / oldP - 1) * 100).toFixed(1) + '%', 'flow', s.id);
  return { ok: true, msg, filled: pr.filled, queued: pr.hitLimit ? pr.left : 0 };
}

/* 主力工具：自動建倉（大戶以上）／自動守線護盤（主力）— 每個時段由伺服器代為下單 */
function smallestN(maxN, ok) { // 最小的 n（1..maxN）使 ok(n) 為真；都不行就回 maxN
  if (!ok(maxN)) return maxN;
  let lo = 1, hi = maxN; while (lo < hi) { const mid = Math.floor((lo + hi) / 2); if (ok(mid)) hi = mid; else lo = mid + 1; }
  return lo;
}
function runTools() {
  Object.values(players).forEach(pl => {
    if (banned.tokens[pl.token]) return;
    if (!pl.builds) pl.builds = []; if (!pl.guards) pl.guards = [];
    pl.builds = pl.builds.filter(b => {
      const s = stocks[b.sid]; if (!s) return false;
      if (b.maxPx && s.p > b.maxPx) { b.ticks = Math.max(1, b.ticks - 1); return true; }
      const n = Math.max(1, Math.ceil(b.left / Math.max(1, b.ticks)));
      const r = placeOrder(pl, b.sid, 'buy', Math.min(n, b.left));
      b.ticks = Math.max(1, b.ticks - 1);
      if (r.ok) { b.left -= (r.filled || 0); if (b.left <= 0) { notify(pl, '✅ 自動建倉完成：' + s.name); return false; } return true; }
      if (/處置/.test(r.msg)) return true;
      notify(pl, '自動建倉 ' + s.name + ' 停止：' + r.msg); return false;
    });
    pl.guards.forEach(g => {
      const s = stocks[g.sid]; if (!s || s.force || s.queue.length) return; const o = posOf(pl, g.sid);
      if (g.sup > 0 && s.p < g.sup) {
        const maxN = Math.floor(pl.cash * g.pct / 100 / (s.p * 1000 * 1.002)); if (maxN < 1) return;
        const n = smallestN(maxN, k => plan(s, 'buy', k).last >= g.sup);
        const r = placeOrder(pl, g.sid, 'buy', n); if (r.ok && r.filled) notify(pl, '🛡 護盤買進 ' + s.name + ' ' + r.filled + ' 張（支撐 ' + g.sup + '）');
      } else if (g.res > 0 && s.p > g.res && o.q > 0) {
        const maxN = Math.max(1, Math.floor(o.q * g.pct / 100));
        const n = smallestN(maxN, k => plan(s, 'sell', k).last <= g.res);
        const r = placeOrder(pl, g.sid, 'sell', n); if (r.ok && r.filled) notify(pl, '🛡 壓力線出貨 ' + s.name + ' ' + r.filled + ' 張（壓力 ' + g.res + '）');
      }
    });
  });
}

/* 鎖板排隊：每個時段有對手盤進來消化 */
function processQueues() {
  stocks.forEach(s => {
    if (!s.queue.length) return;
    const dir = s.queue[0].dir, lock = dir === 'buy' ? s.lu : s.ld;
    if (s.p !== lock) { s.p = lock; }
    let flow = Math.round(s.liq * (0.15 + Math.random() * 0.35));
    for (let i = 0; i < s.queue.length && flow > 0;) {
      const q = s.queue[i], pl = q.pl;
      if (!pl || players[pl.token] !== pl || banned.tokens[pl.token]) { s.queue.splice(i, 1); continue; }
      let f = Math.min(q.left, flow);
      const o = posOf(pl, s.id);
      if (q.side === 'sell') f = Math.min(f, o.q);
      if (q.side === 'cover') f = Math.min(f, o.sh);
      if (f <= 0) { s.queue.splice(i, 1); notify(pl, '排隊單取消（持股已不足）'); continue; }
      const val = f * lock * 1000;
      if (q.side === 'buy' && val + feeOf(val) > pl.cash) { s.queue.splice(i, 1); notify(pl, s.name + ' 排隊單取消：現金不足'); continue; }
      if (q.side === 'short' && Math.round(val * CFG.shortMargin) + feeOf(val) + Math.round(val * CFG.tax) > pl.cash) { s.queue.splice(i, 1); notify(pl, s.name + ' 排隊單取消：保證金不足'); continue; }
      applyFill(pl, s, q.side, f, val);
      q.left -= f; flow -= f; s.vtick += f;
      notify(pl, '排隊成交 ' + s.name + ' ' + f + ' 張 @ ' + lock + (q.left > 0 ? '，還剩 ' + q.left + ' 張' : '，全部成交'));
      if (q.left <= 0) s.queue.splice(i, 1); else i++;
    }
  });
}

function notify(pl, msg) {
  clients.forEach(c => { if (c.pl === pl && c.ws.readyState === 1) send(c.ws, { t: 'note', msg }); });
}

/* ---------------- 新聞 ---------------- */
function pushNews(text, kind, sid) {
  const n = { id: ++newsSeq, time: Date.now(), text, kind: kind || 'info', sid: sid == null ? -1 : sid };
  newsLog.unshift(n); if (newsLog.length > 80) newsLog.length = 80;
  pendingNews.push(n);
}
let pendingNews = [];
function applyNews(s, pct, ticks) { s.news.push({ left: ticks, drift: pct / ticks }); }
const GOOD = ['接獲大單，法人調升評等', '營收創近年新高', '宣布技術突破、取得關鍵專利', '獲外資大舉買超', '財測優於預期'];
const BAD = ['財測下修，市場失望', '產線異常、出貨延遲', '遭主管機關調查', '大股東申報減持', '客戶砍單傳聞擴散'];
function randomEvents() {
  if (Math.random() < 0.04) {
    const s = stocks[Math.floor(Math.random() * stocks.length)], good = Math.random() < 0.5, pct = (0.01 + Math.random() * 0.05) * (good ? 1 : -1), ticks = 12 + Math.floor(Math.random() * 20);
    applyNews(s, pct, ticks);
    pushNews((good ? '📈 ' : '📉 ') + s.name + ' ' + (good ? GOOD : BAD)[Math.floor(Math.random() * 5)], good ? 'good' : 'bad', s.id);
  }
  if (Math.random() < 0.012) {
    const good = Math.random() < 0.5, pct = (0.01 + Math.random() * 0.02) * (good ? 1 : -1), ticks = 20 + Math.floor(Math.random() * 20);
    stocks.forEach(s => applyNews(s, pct * (0.6 + Math.random() * 0.8), ticks));
    pushNews(good ? '🌤 央行釋出寬鬆訊號，大盤走揚' : '⛈ 國際股市重挫，台股承壓', good ? 'good' : 'bad', -1);
  }
}

/* ---------------- 每個時段 ---------------- */
function stepMarket() {
  state.tickNo++; state.dayTick++;
  M.mkt = M.mkt * 0.9 + gauss() * 0.0004;
  SECTORS.forEach(k => { M.sec[k] = M.sec[k] * 0.9 + gauss() * 0.0005; });
  randomEvents();
  processQueues();
  runTools();
  stocks.forEach(s => {
    s.vtick = 0;
    if (s.force) {
      s.p = s.force === 'up' ? s.lu : s.ld;
    } else if (s.queue.length) {
      s.p = s.queue[0].dir === 'buy' ? s.lu : s.ld;
    } else {
      let drift = 0;
      s.news = s.news.filter(n => { drift += n.drift; return --n.left > 0; });
      const r = gauss() * s.vol * CFG.volMult + M.mkt + M.sec[s.sec] * 0.7 + s.mom * 0.25 + 0.003 * Math.log(s.fv / s.p) + drift;
      s.p = rt(clamp(s.p * (1 + r), s.ld, s.lu));
    }
    s.mom *= 0.7;
    s.sus *= 0.985;
    if (s.queue.length && !s.force) s.sus += 1; // 玩家的排隊單把股價鎖在漲跌停，持續鎖板本身就是異常，會累積嫌疑
    if (s.disp > 0) { s.disp--; if (s.disp === 0) pushNews('✅ ' + s.name + ' 處置期滿，恢復正常交易', 'info', s.id); }
    else if (s.sus >= 25) { s.disp = 40; s.watch = 0; s.sus *= 0.5; pushNews('🚨 ' + s.name + ' 被列為處置股票：接下來 40 個時段單筆委託受限', 'bad', s.id); }
    else if (s.sus >= 12 && !s.watch) { s.watch = 1; pushNews('⚠ ' + s.name + ' 股價異常波動，被列為注意股票（再被大單推動可能進入處置）', 'flow', s.id); }
    else if (s.sus < 6) s.watch = 0;
    s.hist.push(s.p); if (s.hist.length > CFG.histLen) s.hist.shift();
    buildBook(s);
  });
  if (state.dayTick >= CFG.dayTicks) rollDay();
  forceCover();
}
function rollDay() {
  state.day++; state.dayTick = 0;
  stocks.forEach(s => {
    s.prev = s.p; s.lu = rt(s.p * 1.1); s.ld = rt(s.p * 0.9);
    s.fv = clamp(s.fv * (1 + gauss() * 0.005), s.p0 * 0.4, s.p0 * 2.5);
    buildBook(s);
  });
  pushNews('🔔 第 ' + state.day + ' 個交易日開盤，漲跌停重新計算', 'info', -1);
}
function forceCover() {
  Object.values(players).forEach(pl => {
    for (const sid in pl.pos) {
      const o = pl.pos[sid], s = stocks[sid];
      if (o.sh > 0 && o.shm + (o.shp - s.p) * o.sh * 1000 < 0.3 * o.shm) {
        const v = o.sh * s.p * 1000, lots = o.sh;
        applyFill(pl, s, 'cover', lots, v);
        notify(pl, '⚠ 融券保證金不足，系統強制回補 ' + s.name + ' ' + lots + ' 張 @ ' + s.p);
      }
    }
  });
}

/* ---------------- 連線 / 廣播 ---------------- */
const clients = new Set();
function send(ws, obj) { try { if (ws.readyState === 1) ws.send(JSON.stringify(obj)); } catch (e) { /* ignore */ } }
const idxVal = () => 20000 * stocks.reduce((a, s) => a + s.p / s.p0, 0) / stocks.length;
const idxPrev = () => 20000 * stocks.reduce((a, s) => a + s.prev / s.p0, 0) / stocks.length;

function broadcastTick() {
  const eqs = Object.values(players).map(pl => ({ pl, e: equity(pl) })).sort((a, b) => b.e - a.e);
  eqs.forEach(x => { // 等級升降
    let t = 0; const r = x.e / (x.pl.start || CFG.startCash); CFG.tierX.forEach((v, i) => { if (r >= v) t = i + 1; });
    x.t = t; if (t > (x.pl.tier || 0)) { x.pl.tier = t; pushNews('👑 ' + x.pl.name + ' 晉升「' + TIER_NAMES[t] + '」', 'good', -1); notify(x.pl, '🎉 你晉升為「' + TIER_NAMES[t] + '」' + (t === 2 ? '，解鎖自動建倉與籌碼榜' : t === 3 ? '，解鎖自動守線（護盤）' : '')); } else if (t < (x.pl.tier || 0)) { x.pl.tier = t; notify(x.pl, '你的等級降為「' + TIER_NAMES[t] + '」'); }
  });
  const holdCache = new Map();
  const holders = sid => { if (!holdCache.has(sid)) holdCache.set(sid, Object.values(players).map(p => [p.name, (p.pos[sid] && p.pos[sid].q) || 0]).filter(x => x[1] > 0).sort((a, b) => b[1] - a[1]).slice(0, 8)); return holdCache.get(sid); };
  const rank = new Map(); eqs.forEach((x, i) => rank.set(x.pl.pid, i + 1));
  const lb = eqs.slice(0, 20).map(x => [x.pl.name, money(x.e), x.pl.pid, x.t]);
  const ix = idxVal(), ip = idxPrev();
  const online = [...clients].filter(c => c.pl).length;
  const common = {
    t: 'tick', day: state.day, dt: state.dayTick, dn: CFG.dayTicks, paused: state.paused, tickMs: CFG.tickMs,
    idx: +ix.toFixed(0), idxch: +((ix / ip - 1) * 100).toFixed(2), online, np: eqs.length,
    s: stocks.map(s => [s.p, +((s.p / s.prev - 1) * 100).toFixed(2), s.force ? (s.force === 'up' ? 1 : 2) : (s.p >= s.lu ? 1 : s.p <= s.ld ? 2 : 0), s.vtick, s.queue.length ? 1 : 0, s.disp > 0 ? 2 : s.watch ? 1 : 0]),
    lb, news: pendingNews, tierX: CFG.tierX
  };
  const adminPlayers = [];
  clients.forEach(c => {
    if (!c.pl) { if (c.admin) return; send(c.ws, common); return; }
    const pl = c.pl, e = equity(pl);
    const me = { cash: money(pl.cash), eq: money(e), rank: rank.get(pl.pid) || 0, start: pl.start || CFG.startCash, pos: {}, tier: pl.tier || 0, builds: (pl.builds || []).map(b => [b.sid, b.left, b.ticks, b.maxPx || 0]), guards: (pl.guards || []).map(g => [g.sid, g.sup, g.res, g.pct]) };
    for (const sid in pl.pos) { const o = pl.pos[sid]; if (o.q || o.sh) me.pos[sid] = [o.q, +o.c.toFixed(2), o.sh, +o.shp.toFixed(2), money(o.shm)]; }
    const msg = Object.assign({}, common, { me });
    if (c.sub != null && stocks[c.sub]) {
      const s = stocks[c.sub];
      msg.bk = { sid: s.id, a: s.bk.a.map(x => [x.p, x.q]), b: s.bk.b.map(x => [x.p, x.q]), lu: s.lu, ld: s.ld, prev: s.prev, q: s.queue.reduce((x, o) => x + o.left, 0), myq: s.queue.filter(o => o.pl === pl).reduce((x, o) => x + o.left, 0), watch: s.watch, disp: s.disp, sus: +s.sus.toFixed(1) };
      if ((pl.tier || 0) >= 2) msg.bk.hold = holders(s.id);
    }
    send(c.ws, msg);
  });
  if ([...clients].some(c => c.admin)) {
    const online = new Set([...clients].filter(c => c.pl).map(c => c.pl.pid));
    Object.values(players).forEach(pl => adminPlayers.push({ pid: pl.pid, name: pl.name, eq: money(equity(pl)), cash: money(pl.cash), on: online.has(pl.pid) ? 1 : 0, last: pl.last, trades: pl.trades, ban: !!banned.tokens[pl.token], tier: pl.tier || 0 }));
    const adm = Object.assign({}, common, {
      t: 'atick', players: adminPlayers.sort((a, b) => b.eq - a.eq).slice(0, 400),
      names: stocks.map(s => s.name), lu: stocks.map(s => s.lu), ld: stocks.map(s => s.ld), fv: stocks.map(s => +s.fv.toFixed(2)),
      queues: stocks.map(s => s.queue.reduce((x, o) => x + o.left, 0)), cfg: { volMult: CFG.volMult, tickMs: CFG.tickMs, startCash: CFG.startCash, tierX: CFG.tierX }, flags: stocks.map(s => [s.watch, s.disp, +s.sus.toFixed(1)])
    });
    clients.forEach(c => { if (c.admin) send(c.ws, adm); });
  }
  pendingNews = [];
}

/* ---------------- 管理指令 ---------------- */
function adminCmd(c, m) {
  const reply = (ok, msg) => send(c.ws, { t: 'ares', ok, msg });
  const sidOk = x => Number.isInteger(x) && x >= 0 && x < stocks.length;
  switch (m.cmd) {
    case 'setPrice': {
      const s = stocks[m.sid]; if (!s) return reply(false, '沒有這檔');
      let p = +m.price; if (!(p > 0)) return reply(false, '價格不正確');
      p = rt(clamp(p, s.ld, s.lu)); const old = s.p; s.p = p; s.force = null; afterTrade(s, old);
      pushNews('⚡ ' + s.name + ' 股價異動：' + old + ' → ' + p, 'flow', s.id);
      return reply(true, s.name + ' 已設為 ' + p + (p !== +m.price ? '（超出漲跌停，已修正）' : ''));
    }
    case 'pump': {
      const s = stocks[m.sid]; if (!s) return reply(false, '沒有這檔'); const pct = +m.pct; if (!isFinite(pct)) return reply(false, '幅度不正確');
      const old = s.p; s.p = rt(clamp(s.p * (1 + pct / 100), s.ld, s.lu)); s.force = null; afterTrade(s, old);
      pushNews((pct > 0 ? '🚀 ' : '💥 ') + s.name + (pct > 0 ? ' 遭大單拉抬 ' : ' 遭大單砸盤 ') + Math.abs(pct) + '%', 'flow', s.id);
      return reply(true, s.name + ' ' + old + ' → ' + s.p);
    }
    case 'lock': {
      const s = stocks[m.sid]; if (!s) return reply(false, '沒有這檔');
      s.force = m.mode === 'up' ? 'up' : m.mode === 'down' ? 'down' : null;
      if (s.force) { const old = s.p; s.p = s.force === 'up' ? s.lu : s.ld; afterTrade(s, old); pushNews('🔒 ' + s.name + (s.force === 'up' ? ' 漲停鎖死' : ' 跌停鎖死'), 'flow', s.id); }
      else { s.queue.length = 0; buildBook(s); pushNews('🔓 ' + s.name + ' 解除鎖板', 'info', s.id); }
      return reply(true, s.force ? '已鎖板' : '已解除');
    }
    case 'news': {
      const pct = (+m.pct || 0) / 100, ticks = clamp(Math.floor(+m.ticks || 20), 1, 600), text = String(m.text || '').slice(0, 80);
      if (!text) return reply(false, '請輸入消息內容');
      if (m.sid === -1 || m.sid === 'all') stocks.forEach(s => applyNews(s, pct, ticks));
      else if (sidOk(m.sid)) applyNews(stocks[m.sid], pct, ticks); else return reply(false, '沒有這檔');
      pushNews((pct > 0 ? '📈 ' : pct < 0 ? '📉 ' : '📢 ') + text, pct > 0 ? 'good' : pct < 0 ? 'bad' : 'info', m.sid === 'all' ? -1 : m.sid);
      return reply(true, '消息已發布');
    }
    case 'announce': { const t = String(m.text || '').slice(0, 100); if (!t) return reply(false, '內容空白'); pushNews('📢 公告：' + t, 'info', -1); return reply(true, '已公告'); }
    case 'pause': state.paused = !!m.on; return reply(true, state.paused ? '已暫停（股價停止變動，仍可下單）' : '已繼續');
    case 'tickMs': CFG.tickMs = clamp(Math.floor(+m.ms || 2000), 200, 20000); return reply(true, '每時段 ' + CFG.tickMs + ' ms');
    case 'vol': CFG.volMult = clamp(+m.v || 1, 0, 10); return reply(true, '波動倍率 ' + CFG.volMult);
    case 'setFv': { const s = stocks[m.sid]; if (!s) return reply(false, '沒有這檔'); const p = +m.price; if (!(p > 0)) return reply(false, '價格不正確'); s.fv = p; return reply(true, s.name + ' 內在價值設為 ' + p + '（股價會慢慢往這裡靠）'); }
    case 'resetMarket': initMarket(); state.day = 1; state.dayTick = 0; state.tickNo = 0; Object.values(players).forEach(pl => { pl.pos = {}; }); stocks.forEach(s => { s.queue = []; }); pushNews('♻ 市場已重置（所有玩家持股清空，現金保留）', 'info', -1); return reply(true, '市場已重置，玩家持股已清空');
    case 'resetPlayers': { Object.values(players).forEach(pl => { pl.pos = {}; pl.cash = CFG.startCash; pl.start = CFG.startCash; pl.trades = 0; }); stocks.forEach(s => { s.queue = []; buildBook(s); }); pushNews('♻ 所有玩家帳戶已重置為起始資金', 'info', -1); return reply(true, '所有玩家已重置'); }
    case 'setTier': { const x = (m.x || []).map(Number); if (x.length !== 3 || x.some(v => !(v > 1)) || !(x[0] < x[1] && x[1] < x[2])) return reply(false, '請輸入由小到大的三個倍數（都要大於 1）'); CFG.tierX = x; return reply(true, '等級門檻（倍）：中實戶 ' + x[0] + '／大戶 ' + x[1] + '／主力 ' + x[2]); }
    case 'setStartCash': { const v = Math.floor(+m.v); if (!(v >= 10000 && v <= 1e13)) return reply(false, '起始資金要在 1 萬～10 兆之間'); CFG.startCash = v; return reply(true, '新玩家起始資金 ' + v + '（既有玩家不變）'); }
    case 'give': { const pl = players[m.token] || Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); const v = Math.floor(+m.amt); if (!isFinite(v)) return reply(false, '金額不正確'); pl.cash += v; notify(pl, '管理員' + (v >= 0 ? '發給你 ' : '扣除你 ') + Math.abs(v) + ' 元'); return reply(true, pl.name + ' 現金 ' + (v >= 0 ? '+' : '') + v); }
    case 'resetPlayer': { const pl = Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); pl.pos = {}; pl.cash = CFG.startCash; stocks.forEach(s => { s.queue = s.queue.filter(o => o.pl !== pl); }); notify(pl, '你的帳戶已被管理員重置'); return reply(true, pl.name + ' 已重置'); }
    case 'kick': { const pl = Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); clients.forEach(x => { if (x.pl === pl) { send(x.ws, { t: 'kicked', msg: '你已被管理員移出遊戲' }); x.ws.close(); } }); return reply(true, '已踢出 ' + pl.name); }
    case 'ban': { const pl = Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); banned.tokens[pl.token] = 1; banned.ips[pl.iph] = 1; clients.forEach(x => { if (x.pl === pl) { send(x.ws, { t: 'kicked', msg: '你已被封鎖' }); x.ws.close(); } }); return reply(true, '已封鎖 ' + pl.name); }
    case 'unban': { const pl = Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); delete banned.tokens[pl.token]; delete banned.ips[pl.iph]; return reply(true, '已解除封鎖 ' + pl.name); }
    case 'delete': { const pl = Object.values(players).find(p => p.pid === m.pid); if (!pl) return reply(false, '找不到玩家'); delete players[pl.token]; stocks.forEach(s => { s.queue = s.queue.filter(o => o.pl !== pl); }); clients.forEach(x => { if (x.pl === pl) { send(x.ws, { t: 'kicked', msg: '你的帳號已被刪除' }); x.ws.close(); } }); return reply(true, '已刪除 ' + pl.name); }
    default: return reply(false, '未知指令');
  }
}

/* ---------------- WebSocket ---------------- */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.json': 'application/json', '.png': 'image/png', '.svg': 'image/svg+xml', '.ico': 'image/x-icon' };
const server = http.createServer((req, res) => {
  let u = decodeURIComponent((req.url || '/').split('?')[0]);
  if (u === '/healthz') { res.writeHead(200); return res.end('ok'); }
  if (u === '/') u = '/index.html';
  const fp = path.normalize(path.join(PUBLIC_DIR, u));
  if (!fp.startsWith(PUBLIC_DIR)) { res.writeHead(403); return res.end('forbidden'); }
  fs.readFile(fp, (err, data) => {
    if (err) { res.writeHead(404); return res.end('not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(fp)] || 'application/octet-stream', 'Cache-Control': 'no-cache', 'X-Content-Type-Options': 'nosniff', 'X-Frame-Options': 'DENY', 'Referrer-Policy': 'no-referrer' });
    res.end(data);
  });
});
const wss = new WebSocketServer({ server, maxPayload: 4096 });
const adminFail = new Map();
function cleanName(n) {
  n = String(n || '').replace(/[\u0000-\u001f\u007f<>"'`&]/g, '').trim().slice(0, 12);
  return n || ('玩家' + Math.floor(100 + Math.random() * 900));
}
function uniqueName(n) {
  const names = new Set(Object.values(players).map(p => p.name));
  if (!names.has(n)) return n;
  for (let i = 2; i < 999; i++) { const t = (n.slice(0, 10) + i); if (!names.has(t)) return t; }
  return n + Math.floor(Math.random() * 1000);
}

wss.on('connection', (ws, req) => {
  const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').toString().split(',')[0].trim();
  const iph = ipHash(ip);
  if (banned.ips[iph]) { send(ws, { t: 'kicked', msg: '此連線已被封鎖' }); return ws.close(); }
  const same = [...clients].filter(c => c.iph === iph).length;
  if (same >= CFG.maxPerIp) { send(ws, { t: 'kicked', msg: '同一網路連線數過多' }); return ws.close(); }
  const c = { ws, pl: null, admin: false, sub: 0, iph, ip, win: [], alive: true };
  clients.add(c);
  ws.on('pong', () => { c.alive = true; });
  send(ws, { t: 'hello', stocks: stocks.map(s => ({ id: s.id, name: s.name, sec: s.sec })), cfg: { startCash: CFG.startCash, tickMs: CFG.tickMs, dayTicks: CFG.dayTicks }, hist: stocks.map(s => s.hist), news: newsLog.slice(0, 30) });
  ws.on('message', raw => {
    const now = Date.now(); c.win = c.win.filter(x => now - x < 1000); c.win.push(now);
    if (c.win.length > 12) return; // 每秒最多 12 個訊息
    let m; try { m = JSON.parse(raw.toString()); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'join') {
      if (c.pl) return;
      let pl = m.token && players[m.token];
      if (pl && banned.tokens[pl.token]) { send(ws, { t: 'kicked', msg: '你已被封鎖' }); return ws.close(); }
      if (!pl) {
        if (Object.keys(players).length >= CFG.maxPlayers) { send(ws, { t: 'err', msg: '玩家人數已滿（' + CFG.maxPlayers + '）' }); return; }
        pl = newPlayer(uniqueName(cleanName(m.name)), ip); pl.token = crypto.randomBytes(16).toString('hex'); players[pl.token] = pl;
        pushNews('👋 ' + pl.name + ' 加入了市場', 'info', -1);
      }
      pl.last = Date.now(); c.pl = pl; c.iph = iph;
      return send(ws, { t: 'joined', pid: pl.pid, name: pl.name, token: pl.token });
    }
    if (m.t === 'sub') { if (Number.isInteger(m.sid) && stocks[m.sid]) c.sub = m.sid; return; }
    if (m.t === 'order') {
      if (!c.pl) return;
      c.pl.last = Date.now();
      const r = placeOrder(c.pl, m.sid, m.side, m.lots);
      return send(ws, { t: 'res', ok: r.ok, msg: r.msg });
    }
    if (m.t === 'cancelq') { // 取消自己的排隊單
      if (!c.pl) return; const s = stocks[m.sid]; if (!s) return;
      const before = s.queue.length; s.queue = s.queue.filter(o => o.pl !== c.pl); buildBook(s);
      return send(ws, { t: 'res', ok: true, msg: before !== s.queue.length ? '已取消排隊單' : '沒有排隊單' });
    }
    if (m.t === 'build' || m.t === 'guard' || m.t === 'cbuild' || m.t === 'cguard') {
      if (!c.pl) return; const pl = c.pl, reply = (ok, msg) => send(ws, { t: 'res', ok, msg }), tier = tierOf(pl);
      if (!pl.builds) pl.builds = []; if (!pl.guards) pl.guards = [];
      const sid = m.sid; if (!Number.isInteger(sid) || !stocks[sid]) return reply(false, '沒有這檔股票');
      if (m.t === 'cbuild') { pl.builds = pl.builds.filter(b => b.sid !== sid); return reply(true, '已取消自動建倉'); }
      if (m.t === 'cguard') { pl.guards = pl.guards.filter(g => g.sid !== sid); return reply(true, '已取消自動守線'); }
      if (m.t === 'build') {
        if (tier < 2) return reply(false, '需要達到「大戶」等級（總資產 ≥ 起始資金 ' + CFG.tierX[1] + ' 倍）才能使用自動建倉');
        const lots = Math.floor(+m.lots), ticks = clamp(Math.floor(+m.ticks || 20), 1, 600), maxPx = +m.maxPx > 0 ? +m.maxPx : 0;
        if (!(lots >= 1) || lots > CFG.maxLots) return reply(false, '目標張數要在 1～' + CFG.maxLots);
        pl.builds = pl.builds.filter(b => b.sid !== sid);
        if (pl.builds.length >= MAX_BUILDS) return reply(false, '最多同時建倉 ' + MAX_BUILDS + ' 檔');
        pl.builds.push({ sid, left: lots, ticks, maxPx }); return reply(true, '開始自動建倉 ' + stocks[sid].name + ' ' + lots + ' 張，分 ' + ticks + ' 個時段' + (maxPx ? '，價格超過 ' + maxPx + ' 先暫停' : ''));
      }
      if (tier < 3) return reply(false, '需要達到「主力」等級（總資產 ≥ 起始資金 ' + CFG.tierX[2] + ' 倍）才能使用自動守線');
      const sup = +m.sup > 0 ? +m.sup : 0, res = +m.res > 0 ? +m.res : 0, pct = clamp(Math.floor(+m.pct || 20), 1, 100);
      if (!sup && !res) return reply(false, '至少要設定支撐價或壓力價其中一個');
      if (sup && res && sup >= res) return reply(false, '支撐價必須低於壓力價');
      pl.guards = pl.guards.filter(g => g.sid !== sid);
      if (pl.guards.length >= MAX_GUARDS) return reply(false, '最多同時守 ' + MAX_GUARDS + ' 檔');
      pl.guards.push({ sid, sup, res, pct }); return reply(true, '已開啟 ' + stocks[sid].name + ' 自動守線：支撐 ' + (sup || '無') + '／壓力 ' + (res || '無') + '，每時段最多動用 ' + pct + '%');
    }
    if (m.t === 'admin') {
      const f = adminFail.get(iph) || { n: 0, t: now }; if (now - f.t > 60000) { f.n = 0; f.t = now; }
      if (f.n >= 5) return send(ws, { t: 'ares', ok: false, msg: '嘗試次數過多，請 1 分鐘後再試' });
      const a = Buffer.from(String(m.pw || '')), b = Buffer.from(ADMIN_PW);
      if (a.length === b.length && crypto.timingSafeEqual(a, b)) { c.admin = true; adminFail.delete(iph); return send(ws, { t: 'ares', ok: true, msg: '管理員登入成功', login: 1 }); }
      f.n++; adminFail.set(iph, f); return send(ws, { t: 'ares', ok: false, msg: '密碼錯誤' });
    }
    if (m.t === 'acmd') { if (!c.admin) return; return adminCmd(c, m); }
  });
  ws.on('close', () => { clients.delete(c); });
  ws.on('error', () => { clients.delete(c); });
});
setInterval(() => { clients.forEach(c => { if (!c.alive) { try { c.ws.terminate(); } catch (e) { /* ignore */ } return; } c.alive = false; try { c.ws.ping(); } catch (e) { /* ignore */ } }); }, 30000);

/* ---------------- 存檔 / 讀檔 ---------------- */
function save() {
  try {
    fs.mkdirSync(path.dirname(DATA_FILE), { recursive: true });
    const snap = {
      state, M, banned, newsSeq, cfg: { startCash: CFG.startCash, volMult: CFG.volMult, tierX: CFG.tierX },
      stocks: stocks.map(s => ({ id: s.id, p: s.p, prev: s.prev, fv: s.fv, lu: s.lu, ld: s.ld, hist: s.hist, news: s.news, mom: s.mom })),
      players
    };
    const txt = JSON.stringify(snap);
    fs.writeFileSync(DATA_FILE + '.tmp', txt); fs.renameSync(DATA_FILE + '.tmp', DATA_FILE);
    if (KV_URL && KV_TOKEN) kv(['SET', 'stock-room-state', txt]).catch(e => console.error('遠端存檔失敗', e.message));
  } catch (e) { console.error('存檔失敗', e.message); }
}
function applySave(d) {
    if (!d) return false;
    state = Object.assign(state, d.state || {}); state.paused = false; M = d.M || M; banned = d.banned || banned; newsSeq = d.newsSeq || 0;
    if (d.cfg) { CFG.startCash = d.cfg.startCash || CFG.startCash; CFG.volMult = d.cfg.volMult || 1; if (d.cfg.tierX) CFG.tierX = d.cfg.tierX; }
    (d.stocks || []).forEach(x => { const s = stocks[x.id]; if (s) Object.assign(s, { p: x.p, prev: x.prev, fv: x.fv, lu: x.lu, ld: x.ld, hist: x.hist, news: x.news || [], mom: x.mom || 0 }); });
    players = d.players || {}; Object.values(players).forEach(p => { p.builds = p.builds || []; p.guards = p.guards || []; p.tier = p.tier || 0; }); stocks.forEach(buildBook);
    return true;
}
function load() {
  try {
    if (!fs.existsSync(DATA_FILE)) return false;
    return applySave(JSON.parse(fs.readFileSync(DATA_FILE, 'utf8')));
  } catch (e) { console.error('讀檔失敗', e.message); return false; }
}
async function loadRemote() {
  if (!KV_URL || !KV_TOKEN) return false;
  try { const txt = await kv(['GET', 'stock-room-state']); if (!txt) return false; return applySave(JSON.parse(txt)); }
  catch (e) { console.error('遠端讀檔失敗', e.message); return false; }
}

/* ---------------- 啟動 ---------------- */
initMarket();
let loaded = false;
function loop() {
  const t0 = Date.now();
  try { if (!state.paused) stepMarket(); else { stocks.forEach(s => { s.vtick = 0; }); } broadcastTick(); } catch (e) { console.error('tick 錯誤', e); }
  setTimeout(loop, Math.max(50, CFG.tickMs - (Date.now() - t0)));
}
if (require.main === module) {
  (async () => { loaded = (await loadRemote()) || load();
  server.listen(PORT, () => {
    console.log('✅ 多人操盤室已啟動：http://localhost:' + PORT);
    console.log('   管理後台：http://localhost:' + PORT + '/admin.html');
    console.log('   管理員密碼：' + ADMIN_PW + (process.env.ADMIN_PASSWORD ? '' : '（隨機產生，建議用環境變數 ADMIN_PASSWORD 自己設定）'));
    console.log(loaded ? '   已讀取存檔：' + Object.keys(players).length + ' 位玩家' : '   全新市場');
  });
  loop();
  setInterval(save, 15000);
  })();
  const bye = () => { save(); process.exit(0); };
  process.on('SIGTERM', bye); process.on('SIGINT', bye);
}
module.exports = { placeOrder, tierOf, runTools, stocks: () => stocks, players: () => players, stepMarket, equity, CFG, _test: { plan, buildBook, newPlayer, tickSize, rt } };

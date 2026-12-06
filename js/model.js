// 侍其資本 SHAKYA CAPITAL｜科目四房貸 × 美元長債 Carry 模型 v2.3 — 機構校正計算核心
const $ = id => document.getElementById(id);
const IDS = ['house','ltv','mrate','myears','grace','rent','vac','rentg','houseg','hassess','htax','lval','ltax','marg','rexp','ins','maint','mgmt',
  'reserve','misc','fee','cashr','y1','d1','yroll','pon','pltv','prate','y2','d2','pcollat','dy','doas2','fx','dr','salary','recog','mcsy','mcsfx'];
const LIMITS = { house:[100,1e5],ltv:[0,80],mrate:[0,20],myears:[10,40],grace:[0,10],rent:[0,1e7],vac:[0,12],rentg:[-20,20],houseg:[-20,20],
  hassess:[0,1e5],htax:[0,10],lval:[0,1e6],ltax:[0,10],rexp:[0,100],ins:[0,1e7],maint:[0,1e8],mgmt:[0,1e7],reserve:[0,1e5],misc:[0,1e8],
  fee:[0,5],cashr:[0,10],y1:[0,20],d1:[0,40],pltv:[0,60],prate:[0,20],y2:[0,20],d2:[0,40],dy:[-500,800],doas2:[-100,600],fx:[-50,50],dr:[0,10],
  salary:[0,1e8],recog:[0,100],mcsy:[5,300],mcsfx:[0.5,30] };
const DEFAULTS = {};
let hmMode = 'mr', mcSeed = 20261207;

function readInputs(writeBack = false) {
  const p = {};
  for (const id of IDS) {
    const el = $(id);
    if (!el) continue;
    if (el.type === 'checkbox') { p[id] = el.checked; continue; }
    let v = parseFloat(el.value);
    if (!Number.isFinite(v)) v = DEFAULTS[id];
    const lim = LIMITS[id];
    if (lim) v = Math.min(Math.max(v, lim[0]), lim[1]);
    if (writeBack && String(v) !== el.value) el.value = v;
    p[id] = v;
  }
  return p;
}

const pmt = (P, annual, years) => {
  if (P <= 0 || years <= 0) return 0;
  const r = annual / 1200, n = years * 12;
  return r === 0 ? P / n : P * r * Math.pow(1 + r, n) / (Math.pow(1 + r, n) - 1);
};

// 起始殖利率修正折現凸性公式：(1 + Δy / (1 + y₀))^(-D) - 1
const priceChg = (D, dy, startYieldDec = 0.045) => {
  if (D <= 0) return 0;
  const denom = Math.max(0.005, 1 + Math.max(0, startYieldDec));
  const ratio = 1 + dy / denom;
  return ratio <= 0.05 ? -0.95 : Math.pow(ratio, -D) - 1;
};

const MR_CALL = 1.30, MR_WARN = 1.40, MR_TARGET = 5 / 3;

// 逐月模擬準備金可支撐月數（完全對齊寬限期與本息攤還期切換）
function calcExactRunwayMonths(reserve, graceMonths, totalMonths, graceMonthlyNet, amortMonthlyNet) {
  let bal = reserve;
  for (let mIdx = 1; mIdx <= totalMonths; mIdx++) {
    bal += (mIdx <= graceMonths ? graceMonthlyNet : amortMonthlyNet);
    if (bal < 0) return mIdx - 1 + Math.max(0, (bal - (mIdx <= graceMonths ? graceMonthlyNet : amortMonthlyNet)) / Math.abs(mIdx <= graceMonths ? graceMonthlyNet : amortMonthlyNet));
  }
  return Infinity;
}

function compute(p) {
  const house = p.house * 1e4, loan = house * p.ltv / 100;
  const grace = Math.min(p.grace || 0, p.myears - 1), amortYears = Math.max(1, p.myears - grace);
  const setupFee = loan > 0 ? loan * 1.2 * 0.001 : 0, miscCost = loan > 0 ? p.misc : 0, feeR = p.fee / 100;
  const afterLoanCost = Math.max(0, loan - setupFee - miscCost);
  const reserve = Math.min(p.reserve * 1e4, afterLoanCost);
  const investable = Math.max(0, afterLoanCost - reserve);
  const bond1 = investable / (1 + feeR);
  const pledge = p.pon ? bond1 * p.pltv / 100 : 0;
  const bond2 = pledge / (1 + feeR);
  const oneTime = (loan - afterLoanCost) + (investable - bond1) + (pledge - bond2);

  // 持有成本（年）
  const rentYear = p.rent * (12 - p.vac);
  const hold = { htax: p.hassess * 1e4 * p.htax / 100, ltax: p.lval * 1e4 * p.ltax / 100,
    itax: rentYear * (1 - p.rexp / 100) * p.marg, other: p.ins + p.maint + p.mgmt * 12 };
  const holdYear = hold.htax + hold.ltax + hold.itax + hold.other;

  const fxF = 1 + p.fx / 100, dy = p.dy / 10000, doas2 = (p.doas2 || 0) / 10000;
  const y1Dec = p.y1 / 100, y2Dec = p.y2 / 100;
  const pc1 = priceChg(p.d1, dy, y1Dec);
  const pc2 = priceChg(p.d2, dy + doas2, y2Dec);

  const mk = (rateAdd, f) => {
    const mpay = loan > 0 ? pmt(loan, p.mrate + rateAdd, amortYears) : 0;
    const gracePay = loan * (p.mrate + rateAdd) / 1200;
    const r = { rent: rentYear / 12, inc1: bond1 * p.y1 / 1200 * f, inc2: bond2 * p.y2 / 1200 * f,
      mort: mpay, gracePay, cliff: mpay - gracePay, pint: pledge * (p.prate + rateAdd) / 1200,
      htax: hold.htax / 12, ltax: hold.ltax / 12, itax: hold.itax / 12, other: hold.other / 12 };
    r.inflow = r.rent + r.inc1 + r.inc2;
    r.outflow = r.mort + r.pint + r.htax + r.ltax + r.itax + r.other;
    r.net = r.inflow - r.outflow;
    r.graceNet = r.inflow - (r.gracePay + r.pint + r.htax + r.ltax + r.itax + r.other);
    r.principal = mpay - gracePay;
    r.nwGain = r.net + r.principal;
    return r;
  };
  const base = mk(0, 1), stress = mk(p.dr, fxF);

  const V1_usd = bond1 * (1 + pc1), V2_usd = bond2 * (1 + pc2);
  const V1 = V1_usd * fxF, V2 = V2_usd * fxF;
  const collat0 = p.pcollat ? (bond1 + bond2) : bond1;
  const collatS = p.pcollat ? (V1 + V2) : V1;
  const mrBase = pledge > 0 ? collat0 / pledge : Infinity, mr = pledge > 0 ? collatS / pledge : Infinity;
  const gapCollat = pledge > 0 ? Math.max(0, MR_TARGET * pledge - collatS) : 0;
  const gapRepay = pledge > 0 ? Math.max(0, pledge - collatS / MR_TARGET) : 0;

  // 觸發 130% 所需公債殖利率變動（在目前匯率與二層利差下）與匯率變動
  let trigBp = null, trigFx = null;
  if (pledge > 0 && bond1 > 0) {
    const needVal = MR_CALL * pledge / fxF;
    if (!p.pcollat) {
      const targetRatio = needVal / bond1;
      const denom1 = 1 + Math.max(0, y1Dec);
      trigBp = p.d1 <= 0 ? (targetRatio >= 1 ? 0 : Infinity) : (Math.pow(targetRatio, -1 / p.d1) - 1) * denom1 * 1e4;
    } else if (p.d1 <= 0 && p.d2 <= 0) {
      trigBp = Infinity;
    } else {
      let lo = -0.5, hi = 5.0;
      const valAt = y => bond1 * (1 + priceChg(p.d1, y, y1Dec)) + bond2 * (1 + priceChg(p.d2, y + doas2, y2Dec));
      if (valAt(hi) > needVal) trigBp = Infinity;
      else { for (let i = 0; i < 60; i++) { const mid = (lo + hi) / 2; valAt(mid) > needVal ? lo = mid : hi = mid; } trigBp = hi * 1e4; }
    }
    const collatNoFx = p.pcollat ? (V1_usd + V2_usd) : V1_usd;
    trigFx = (MR_CALL * pledge / collatNoFx - 1) * 100;
  }

  const nw0 = house + bond1 + bond2 + reserve - loan - pledge;
  const nwS = house + V1 + V2 + reserve - loan - pledge;
  const assets0 = house + bond1 + bond2 + reserve;
  const runwayB = calcExactRunwayMonths(reserve, grace * 12, p.myears * 12, base.graceNet, base.net);
  const runwayS = calcExactRunwayMonths(reserve, grace * 12, p.myears * 12, stress.graceNet, stress.net);

  // 增量 carry：相對「只持有房子、不借款」
  const incrMonthly = base.inc1 + base.inc2 - loan * p.mrate / 1200 - base.pint;
  const incrYear = incrMonthly * 12, expo = bond1 + bond2;
  const carryPct = expo > 0 ? incrYear / expo * 100 : 0;
  const beFx = expo > 0 ? -carryPct : 0;
  const dv = bond1 * (p.d1 / (1 + y1Dec)) + bond2 * (p.d2 / (1 + y2Dec));
  const beBp = dv > 0 ? incrYear / dv * 1e4 : 0;

  // DSR 與海外所得檢核
  const recogR = p.recog / 100;
  const recIncomeApply = p.salary + base.rent * recogR;
  const dsrApply = recIncomeApply > 0 ? base.mort / recIncomeApply * 100 : Infinity;
  const recIncome = p.salary + (base.rent + base.inc1 + base.inc2) * recogR;
  const dsrPostBank = recIncome > 0 ? base.mort / recIncome * 100 : Infinity;
  const debtSvc = base.mort + base.pint;
  const dsr = recIncome > 0 ? debtSvc / recIncome * 100 : Infinity;
  const offshoreYear = (base.inc1 + base.inc2) * 12;

  return { p, house, loan, grace, amortYears, setupFee, oneTime, reserve, bond1, bond2, pledge, collat0, collatS,
    hold, holdYear, base, stress, fxF, pc1, pc2, V1_usd, V2_usd, V1, V2, mrBase, mr, gapCollat, gapRepay, trigBp, trigFx,
    nw0, nwS, assets0, runwayB, runwayS, incrYear, expo, carryPct, beFx, beBp,
    recIncomeApply, dsrApply, recIncome, dsrPostBank, debtSvc, dsr, offshoreYear };
}

function series(m) {
  const p = m.p, N = p.myears, G = m.grace, rows = [];
  const cashRate = (p.cashr || 0) / 100;

  const run = (rateAdd, f, V1_usd, V2_usd, V1_twd, V2_twd, dyBp, doas2Bp) => {
    const rate = (p.mrate + rateAdd) / 1200;
    const payAmort = m.loan > 0 ? pmt(m.loan, p.mrate + rateAdd, m.amortYears) : 0;
    const payGrace = m.loan * rate;
    const shortfallRate = (p.prate + rateAdd) / 100;
    let bal = m.loan, cashPool = m.reserve, exhaustYear = null;
    const out = [{ nw: m.house + V1_twd + V2_twd + m.reserve - m.loan - m.pledge, bal, cum: 0 }];

    for (let y = 1; y <= N; y++) {
      const inGrace = y <= G, pay = inGrace ? payGrace : payAmort;
      const g = Math.pow(1 + p.rentg / 100, y - 1), rentY = p.rent * (12 - p.vac) * g;
      const holdY = m.hold.htax + m.hold.ltax + rentY * (1 - p.rexp / 100) * p.marg + m.hold.other;

      // v2.3 校正：恆定存續期 ETF 換債配息向「當期美元市值 × 新殖利率」指數收斂，消除原始成本虛增幽靈配息
      const w1 = (p.yroll && dyBp !== 0 && p.d1 > 0) ? (1 - Math.exp(-y / p.d1)) : 0;
      const w2 = (p.yroll && (dyBp !== 0 || doas2Bp !== 0) && p.d2 > 0) ? (1 - Math.exp(-y / p.d2)) : 0;
      const newY1 = Math.max(0, p.y1 + dyBp / 100);
      const newY2 = Math.max(0, p.y2 + (dyBp + doas2Bp) / 100);
      const inc1Usd = (1 - w1) * (m.bond1 * p.y1 / 100) + w1 * (V1_usd * newY1 / 100);
      const inc2Usd = (1 - w2) * (m.bond2 * p.y2 / 100) + w2 * (V2_usd * newY2 / 100);
      const incY = (inc1Usd + inc2Usd) * f;

      const pintY = m.pledge * (p.prate + rateAdd) / 100;
      if (!inGrace) {
        for (let k = 0; k < 12; k++) { const i = bal * rate; bal = Math.max(0, bal - (pay - i)); }
      }
      // 資金池利息：正餘額按閒置現金再投資率計息，負餘額（準備金耗盡透支）計入融資成本
      const poolInt = cashPool >= 0 ? (cashPool * cashRate) : (cashPool * shortfallRate);
      cashPool += poolInt + rentY + incY - pay * 12 - pintY - holdY;
      if (exhaustYear === null && cashPool < 0) exhaustYear = y;
      const hv = m.house * Math.pow(1 + p.houseg / 100, y);
      out.push({ nw: hv + V1_twd + V2_twd + cashPool - bal - m.pledge, bal, cum: cashPool - m.reserve });
    }
    out.exhaustYear = exhaustYear;
    return out;
  };

  // 對照組：只買房收租（0 貸款、0 買債，累積現金以相同 cashr 計息以確保公平對比）
  const runUnlev = () => {
    let cumU = 0; const out = [{ nw: m.house, cum: 0 }];
    for (let y = 1; y <= N; y++) {
      const g = Math.pow(1 + p.rentg / 100, y - 1), rentY = p.rent * (12 - p.vac) * g;
      const holdY = m.hold.htax + m.hold.ltax + rentY * (1 - p.rexp / 100) * p.marg + m.hold.other;
      cumU += cumU * cashRate + (rentY - holdY);
      const hv = m.house * Math.pow(1 + p.houseg / 100, y);
      out.push({ nw: hv + cumU, cum: cumU });
    }
    return out;
  };

  const b = run(0, 1, m.bond1, m.bond2, m.bond1, m.bond2, 0, 0);
  const s = run(p.dr, m.fxF, m.V1_usd, m.V2_usd, m.V1, m.V2, p.dy, p.doas2 || 0);
  const u = runUnlev();
  for (let y = 0; y <= N; y++) {
    rows.push({ y, nwB: b[y].nw, nwS: s[y].nw, nwU: u[y].nw, balB: b[y].bal, cumB: b[y].cum, cumS: s[y].cum });
  }
  rows.exhaustYearB = b.exhaustYear;
  rows.exhaustYearS = s.exhaustYear;
  return rows;
}

// ===================== 顯示與熱力矩陣 =====================
const fmt = n => (n < 0 ? '-' : '') + 'NT$ ' + Math.round(Math.abs(n)).toLocaleString();
const sgn = n => (n >= 0 ? '+' : '') + fmt(n).replace('--', '-');
const wan = n => (n < 0 ? '-' : '') + (Math.abs(n) / 1e4).toLocaleString(undefined, { maximumFractionDigits: 1 }) + ' 萬';
const sgnWan = n => (n >= 0 ? '+' : '') + wan(n);
const pct = (n, d = 1) => Number.isFinite(n) ? n.toFixed(d) + '%' : '∞';
const color = n => n >= 0 ? 'text-emerald-400' : 'text-rose-400';
const line = (k, v, cls = 'text-slate-200') => `<div class="flex justify-between gap-2"><span class="text-slate-400">${k}</span><span class="mono ${cls}">${v}</span></div>`;
let chart = null, lastRows = [];

function renderHeatmap(p) {
  const dys = [-100, -50, 0, 100, 200, 300];
  const fxs = [10, 5, 0, -5, -10, -15];
  let html = `<table class="w-full text-[11px] mono border-collapse text-center"><thead><tr class="text-slate-400 border-b border-slate-800">
    <th class="p-1.5 text-left">匯率 \\ 殖利率</th>${dys.map(d => `<th class="p-1.5">${d > 0 ? '+' : ''}${d}bp</th>`).join('')}</tr></thead><tbody>`;
  for (const fx of fxs) {
    html += `<tr class="border-b border-slate-800/60"><td class="p-1.5 text-left font-semibold text-slate-300">${fx > 0 ? '+' : ''}${fx}%</td>`;
    for (const dy of dys) {
      const m = compute({ ...p, dy, fx });
      const active = Math.abs(p.dy - dy) < 3 && Math.abs(p.fx - fx) < 0.3;
      const ring = active ? 'ring-2 ring-blue-400 font-black' : '';
      let txt = '', cls = '';
      if (hmMode === 'mr') {
        if (!p.pon || m.pledge <= 0) { txt = '未質押'; cls = 'text-slate-500'; }
        else {
          txt = (m.mr * 100).toFixed(0) + '%';
          cls = m.mr < MR_CALL ? 'bg-rose-950/80 text-rose-300 font-bold' : m.mr < MR_TARGET ? 'bg-amber-950/70 text-amber-300' : 'bg-emerald-950/50 text-emerald-300';
        }
      } else if (hmMode === 'nw') {
        const diff = m.nwS - m.nw0;
        txt = (diff >= 0 ? '+' : '') + (diff / 1e4).toFixed(0) + '萬';
        cls = diff >= 0 ? 'bg-emerald-950/50 text-emerald-300' : diff > -150e4 ? 'bg-amber-950/60 text-amber-300' : 'bg-rose-950/80 text-rose-300';
      } else {
        const net = m.stress.net;
        txt = (net >= 0 ? '+' : '-') + (Math.abs(net) / 1e3).toFixed(1) + 'k';
        cls = net >= 0 ? 'bg-emerald-950/50 text-emerald-300' : net > -15000 ? 'bg-amber-950/60 text-amber-300' : 'bg-rose-950/80 text-rose-300';
      }
      html += `<td data-hmdy="${dy}" data-hmfx="${fx}" class="p-1.5 cursor-pointer hover:opacity-80 transition rounded ${cls} ${ring}" title="點擊套用：Δy=${dy}bp, FX=${fx}%">${txt}</td>`;
    }
    html += `</tr>`;
  }
  html += `</tbody></table>`;
  $('hm-wrap').innerHTML = html;
  $('hm-wrap').querySelectorAll('td[data-hmdy]').forEach(td => td.addEventListener('click', () => {
    $('dy').value = td.dataset.hmdy; $('fx').value = td.dataset.hmfx; render();
  }));
}

function render(e) {
  const m = compute(readInputs(e && e.type === 'change')), p = m.p, b = m.base, s = m.stress;
  try { localStorage.setItem('carry_model_v23_params', JSON.stringify(p)); } catch (_) {}

  $('l-house').textContent = `NT$ ${p.house.toLocaleString()} 萬`;
  $('l-ltv').textContent = `${p.ltv}%（${wan(m.loan)}）`;
  $('l-pltv').textContent = `${p.pltv}%（${wan(m.pledge)}）`;
  $('l-dy').textContent = `${p.dy > 0 ? '+' : ''}${p.dy} bp`;
  $('l-doas2').textContent = `${p.doas2 > 0 ? '+' : ''}${p.doas2} bp`;
  $('l-fx').textContent = `${p.fx > 0 ? '+' : ''}${p.fx}%${p.fx < 0 ? '（台幣升值）' : p.fx > 0 ? '（台幣貶值）' : ''}`;
  $('l-dr').textContent = `+${p.dr.toFixed(3)}%`;
  $('pbox').style.opacity = p.pon ? 1 : .4; $('pbox').style.pointerEvents = p.pon ? 'auto' : 'none';

  // KPI
  $('k-net').textContent = sgn(b.net); $('k-net').className = `text-xl font-black mono mt-1 ${color(b.net)}`;
  $('k-net-s').innerHTML = m.grace > 0
    ? `寬限期內 <span class="${color(b.graceNet)}">${sgn(b.graceNet)}</span> • 壓力還本 <span class="${color(s.net)}">${sgn(s.net)}</span>`
    : `壓力後 <span class="${color(s.net)}">${sgn(s.net)}</span>`;
  const mrCls = !p.pon ? 'text-slate-400' : m.mr < MR_CALL ? 'text-rose-500 animate-pulse' : m.mr < MR_WARN ? 'text-amber-400' : 'text-emerald-400';
  $('k-mr').textContent = p.pon ? pct(m.mr * 100) : '未質押'; $('k-mr').className = `text-xl font-black mono mt-1 ${mrCls}`;
  const loss = m.nwS - m.house;
  $('k-nw').textContent = wan(m.nwS); $('k-nw').className = `text-xl font-black mono mt-1 ${color(loss)}`;
  $('k-nw-s').innerHTML = `自有資金 ${wan(m.house)}，變動 <span class="${color(loss)}">${pct(loss / m.house * 100)}</span>`;
  $('k-dsr').textContent = pct(m.dsr); $('k-dsr').className = `text-xl font-black mono mt-1 ${m.dsr <= 50 ? 'text-emerald-400' : m.dsr <= 70 ? 'text-amber-400' : 'text-rose-400'}`;
  $('k-carry').textContent = pct(m.carryPct, 2); $('k-carry').className = `text-xl font-black mono mt-1 ${color(m.carryPct)}`;
  $('k-carry-s').textContent = `${wan(m.incrYear)}/年，曝險 ${wan(m.expo)}`;

  // 現金流表與寬限期斷崖提示
  const gBadge = $('cf-grace-badge'), gBox = $('cf-grace-box');
  if (m.grace > 0) {
    $('cf-title').innerHTML = `<i data-lucide="receipt" class="w-4 h-4 text-emerald-400"></i>每月現金流對帳（第 ${m.grace + 1} 年起本息攤還期｜剩餘 ${m.amortYears} 年攤還）`;
    gBadge.textContent = `前 ${m.grace} 年寬限期只繳息`; gBadge.classList.remove('hidden');
    gBox.classList.remove('hidden');
    gBox.innerHTML = `<div class="text-[11.5px] space-y-1 bg-blue-950/25 border border-blue-800/40 rounded-lg p-2.5">
      <div class="font-bold text-blue-300">⚡ 寬限期（前 ${m.grace} 年）vs 寬限期屆滿後（第 ${m.grace + 1}~${p.myears} 年）現金流斷崖對比</div>
      ${line(`寬限期內月繳息（不還本）`, `${fmt(b.gracePay)}（壓力後 ${fmt(s.gracePay)}）`, 'text-slate-300')}
      ${line(`寬限期內月淨現金流`, `基準 <span class="${color(b.graceNet)}">${sgn(b.graceNet)}</span> ／ 壓力 <span class="${color(s.graceNet)}">${sgn(s.graceNet)}</span>`)}
      ${line(`寬限期後月付金跳升（斷崖差額）`, `+${fmt(b.cliff)}/月（壓力後 +${fmt(s.cliff)}/月）`, 'text-rose-400 font-bold')}
    </div>`;
  } else {
    $('cf-title').innerHTML = `<i data-lucide="receipt" class="w-4 h-4 text-emerald-400"></i>每月現金流對帳（第 1 個月｜無寬限期）`;
    gBadge.classList.add('hidden'); gBox.classList.add('hidden');
  }

  const taxableRentPct = Math.max(0, 100 - p.rexp).toFixed(0);
  const R = [['房租收入（已扣空租）', 'rent', 1], ['第一層美債 ETF 配息', 'inc1', 1], ['第二層投等債配息', 'inc2', 1, !p.pon], ['= 總流入', 'inflow', 1, false, 1],
    ['房貸本息（機動利率）', 'mort', -1], ['質押借貸利息', 'pint', -1, !p.pon], ['房屋稅', 'htax', -1], ['地價稅（一般稅率）', 'ltax', -1],
    [`租賃所得稅（租金 × ${taxableRentPct}% × 邊際稅率）`, 'itax', -1], ['保險＋修繕＋管理費', 'other', -1], ['= 總流出', 'outflow', -1, false, 1],
    ['月淨現金流（還本期）', 'net', 0, false, 2], ['其中房貸還本（負債減少）', 'principal', 0], ['月淨值增加（淨現金流＋還本）', 'nwGain', 0, false, 2]];
  $('cf-rows').innerHTML = R.filter(r => !r[3]).map(([n, k, sign, , bold]) => {
    const f = v => sign === 1 ? '+' + fmt(v) : sign === -1 ? '-' + fmt(v) : sgn(v);
    const c = v => sign === 1 ? 'text-emerald-400' : sign === -1 ? 'text-rose-400' : color(v);
    return `<div class="row ${bold ? 'font-bold bg-slate-950/40' : ''}"><span class="text-slate-300">${n}</span><span class="text-right mono ${c(b[k])}">${f(b[k])}</span><span class="text-right mono ${c(s[k])}">${f(s[k])}</span></div>`;
  }).join('');

  // 維持率
  const fill = $('m-fill'), badge = $('m-badge');
  if (!p.pon) {
    fill.style.width = '100%'; fill.className = 'h-full bg-slate-700';
    badge.textContent = '未啟用質押'; badge.className = 'badge text-slate-400 border-slate-600';
    $('m-info').innerHTML = line('第二層', '未啟用，無追繳風險');
  } else {
    fill.style.width = Math.min(100, Math.max(2, (m.mr * 100 - 100) / 2)) + '%';
    let st, info = '';
    if (m.mr < MR_CALL) {
      st = ['⚠️ 已低於 130%：追繳', 'text-rose-400 border-rose-500/40', 'bg-rose-600 animate-pulse'];
      info = line('2 營業日內補擔保品至 166.7%', wan(m.gapCollat), 'text-rose-400') + line('或 直接還款（較省）', wan(m.gapRepay), 'text-rose-400') +
        (p.pcollat ? `<p class="text-[10.5px] text-amber-300">註：二層已併入整戶擔保品，賣出二層償債會同步減少擔保品。</p>`
          : line('可賣出第二層部位支應', wan(m.V2), m.V2 >= m.gapRepay ? 'text-emerald-400' : 'text-rose-400')) +
        `<p class="text-[10.5px] text-rose-300">未補足且仍 &lt;130%，第 3 營業日起券商處分擔保品。</p>`;
    } else if (m.mr < MR_WARN) {
      st = ['⚡ 130~140%：自訂預警（尚未追繳）', 'text-amber-400 border-amber-500/40', 'bg-amber-500'];
      info = line('若要回到 166.7%：還款', wan(m.gapRepay), 'text-amber-400');
    } else st = ['安全', 'text-emerald-400 border-emerald-500/40', 'bg-emerald-500'];
    badge.textContent = st[0]; badge.className = 'badge ' + st[1]; fill.className = 'h-full ' + st[2];
    const fmtBp = v => !Number.isFinite(v) ? '單靠殖利率無法觸發' : `${v >= 0 ? '+' : ''}${Math.round(v)} bp`;
    const fmtFx = v => `${v >= 0 ? '+' : ''}${pct(v)}`;
    const tb = m.mr < MR_CALL ? `已觸發（臨界 ${fmtBp(m.trigBp)}）` : fmtBp(m.trigBp);
    const tfx = m.mr < MR_CALL ? `已觸發（臨界 ${fmtFx(m.trigFx)}）` : fmtFx(m.trigFx);
    $('m-info').innerHTML = line('計算基準', p.pcollat ? '一層＋二層整戶擔保品' : '僅一層擔保品（二層留作備援）', 'text-purple-300') +
      line('初始 → 壓力後維持率', `${pct(m.mrBase * 100)} → ${pct(m.mr * 100)}`) +
      line('計入擔保品市值（壓力後）', wan(m.collatS)) + line('質押借款', wan(m.pledge)) + info +
      line('觸發 130% 需殖利率變動（現匯率下）', tb, m.mr < MR_CALL ? 'text-rose-400' : 'text-amber-300') +
      line('觸發 130% 需 USD/TWD 變動（現殖利率下）', tfx, m.mr < MR_CALL ? 'text-rose-400' : 'text-amber-300');
  }

  lastRows = series(m);
  const lastRow = lastRows[lastRows.length - 1];
  const fmtRunway = (rw, exY) => {
    if (!Number.isFinite(rw)) return `<span class="text-emerald-400">全期不耗盡（含寬限期現金流）</span>`;
    return `<span class="${rw < 24 ? 'text-rose-400 font-bold' : 'text-amber-300'}">約 ${rw.toFixed(1)} 個月${exY ? `（第 ${exY} 年耗盡）` : ''}</span>`;
  };

  // 淨值與準備金 Runway
  $('nw-info').innerHTML = line('自有資金（現金購屋）', wan(m.house)) + line('一次性成本（規費/代書/手續費）', '-' + wan(m.oneTime), 'text-rose-400') +
    line('第 0 年淨值', wan(m.nw0)) + line('一層市值變動（存續期＋匯率）', wan(m.V1 - m.bond1), color(m.V1 - m.bond1)) +
    line('二層市值變動（含 ΔOAS＋匯率）', wan(m.V2 - m.bond2), color(m.V2 - m.bond2)) + line('壓力後淨值', wan(m.nwS), color(m.nwS - m.nw0)) +
    line('總資產 / 自有資金', (m.assets0 / m.nw0).toFixed(2) + ' 倍') + line('債券曝險 / 自有資金', pct(m.expo / m.nw0 * 100, 0), 'text-amber-300') +
    line('負債比（負債 / 資產）', pct((m.loan + m.pledge) / m.assets0 * 100)) +
    `<div class="pt-1 mt-1 border-t border-slate-800/80 space-y-1">` +
    line(`準備金（${wan(m.reserve)}）可支撐期｜基準`, fmtRunway(m.runwayB, lastRows.exhaustYearB)) +
    line(`準備金（${wan(m.reserve)}）可支撐期｜壓力`, fmtRunway(m.runwayS, lastRows.exhaustYearS)) + `</div>`;

  // Carry 與無槓桿對照
  const posCarry = m.incrYear > 0;
  const diffEndB = lastRow.nwB - lastRow.nwU, diffEndS = lastRow.nwS - lastRow.nwU;
  $('carry-info').innerHTML = line('只持有房子：月淨現金流', sgn(b.rent - (b.htax + b.ltax + b.itax + b.other))) +
    line('槓桿增量（配息 − 房貸利息 − 質押利息）', sgn(m.incrYear / 12) + '/月', color(m.incrYear)) +
    line('增量年收益 / 債券曝險', pct(m.carryPct, 2), color(m.carryPct)) +
    line('一年 carry 歸零：台幣升值', posCarry ? pct(-m.beFx, 2) : '已為負 Carry（無緩衝）', posCarry ? 'text-amber-300' : 'text-rose-400') +
    line('一年 carry 歸零：殖利率上升', posCarry ? `+${Math.round(m.beBp)} bp` : '已為負 Carry（無緩衝）', posCarry ? 'text-amber-300' : 'text-rose-400') +
    `<div class="pt-1 mt-1 border-t border-slate-800/80 space-y-1">` +
    line(`第 ${p.myears} 年相對「只買房(${p.cashr.toFixed(1)}%現金息)」基準`, sgnWan(diffEndB), color(diffEndB)) +
    line(`第 ${p.myears} 年相對「只買房(${p.cashr.toFixed(1)}%現金息)」壓力`, sgnWan(diffEndS), color(diffEndS)) + `</div>` +
    `<p class="text-[10.5px] text-slate-500">兩組累積正現金皆以相同 ${p.cashr.toFixed(1)}% 計息；負現金計入透支融資成本。</p>`;

  // DSR 與海外所得稅務檢核
  const dsrCls = v => v <= 50 ? 'text-emerald-400' : v <= 70 ? 'text-amber-400' : 'text-rose-400';
  const verdict = m.dsr <= 50 ? ['多數銀行可接受', 'text-emerald-400'] : m.dsr <= 70 ? ['邊緣，視銀行而定', 'text-amber-400'] : ['偏高，難以再增貸', 'text-rose-400'];
  const amtWarn = m.offshoreYear >= 1e6;
  $('dsr-info').innerHTML = line('薪資收入', fmt(p.salary)) + line(`租金＋配息 × ${p.recog}% 認列`, fmt(m.recIncome - p.salary)) +
    line('① 申貸當下銀行 DSR（未買債、僅薪資+房租）', pct(m.dsrApply), dsrCls(m.dsrApply)) +
    line('② 貸後一年銀行聯徵 DSR（含債息、不含質押息）', pct(m.dsrPostBank), dsrCls(m.dsrPostBank)) +
    line('③ 個人真實總收支比（房貸+質押息 ÷ 認列總收）', `${pct(m.dsr)}（${verdict[0]}）`, verdict[1]) +
    `<div class="pt-1 mt-1 border-t border-slate-800/80 space-y-1">` +
    line('全年海外債息合計（代號 71）', fmt(m.offshoreYear) + '/年', amtWarn ? 'text-amber-300' : 'text-emerald-400') +
    line('最低稅負制（AMT）檢核', amtWarn ? '⚠️ 達 100 萬申報門檻（750萬內免稅）' : '✅ 未達 100 萬免申報門檻', amtWarn ? 'text-amber-300' : 'text-emerald-400') +
    `</div><p class="text-[10.5px] text-slate-500">初次申辦科目四時尚未買債，銀行僅看 ①；滿一年後增貸/轉貸才看 ②。</p>`;

  // 圖表
  $('chart-title').innerHTML = `<i data-lucide="line-chart" class="w-4 h-4 text-blue-400"></i>${p.myears} 年淨值軌跡（基準 vs 壓力 vs 只買房收租對照組）`;
  const ds = [
    ['淨值（基準）', 'nwB', '#3b82f6', true],
    [`對照組：只買房收租（現金息 ${p.cashr.toFixed(1)}%）`, 'nwU', '#22d3ee', false, [6, 3]],
    ['淨值（壓力｜換債按當期NAV）', 'nwS', '#f59e0b'],
    ['剩餘房貸', 'balB', '#f43f5e'],
    ['累積現金（基準）', 'cumB', '#10b981', false, [3, 3]]
  ];
  if (chart) chart.destroy();
  chart = new Chart($('chart'), { type: 'line',
    data: { labels: lastRows.map(r => `第${r.y}年`), datasets: ds.map(([l, k, c, f, d]) => ({ label: l, data: lastRows.map(r => Math.round(r[k])), borderColor: c,
      backgroundColor: f ? 'rgba(59,130,246,.08)' : 'transparent', fill: !!f, borderDash: d || [], tension: .2, borderWidth: 2, pointRadius: 0 })) },
    options: { responsive: true, maintainAspectRatio: false, interaction: { mode: 'index', intersect: false },
      plugins: { legend: { labels: { color: '#94a3b8', font: { size: 10 } } }, tooltip: { callbacks: { label: c => `${c.dataset.label}: ${wan(c.raw)}` } } },
      scales: { x: { ticks: { color: '#64748b', font: { size: 10 } }, grid: { color: '#1e293b' } },
        y: { ticks: { color: '#64748b', font: { size: 10 }, callback: v => (v / 1e4).toFixed(0) + '萬' }, grid: { color: '#1e293b' } } } } });

  renderHeatmap(p);
  renderBacktest(m);
  renderMonteCarlo(m);
  lucide.createIcons();
}

// ===================== Phase 3：2020-2025 歷史真實債災回測引擎（v2.3：納入台灣央行升息與整戶上限校正） =====================
const HIST_YEARS = [
  { yr: 2020, name: '2020底 (疫情零利率高點)', yEnd: 1.45, yPeak: 1.45, igOasPeak: 1.05, fxEnd: 28.10, fxWorst: 28.10, dr: 0.000 },
  { yr: 2021, name: '2021 (通膨初現)',         yEnd: 1.94, yPeak: 2.35, igOasPeak: 1.00, fxEnd: 27.68, fxWorst: 27.52, dr: 0.000 },
  { yr: 2022, name: '2022 (Fed暴力升息17碼)',  yEnd: 4.14, yPeak: 4.59, igOasPeak: 1.65, fxEnd: 30.71, fxWorst: 29.80, dr: 0.625 },
  { yr: 2023, name: '2023 (10月美債破5.3%)',   yEnd: 4.20, yPeak: 5.30, igOasPeak: 1.50, fxEnd: 30.73, fxWorst: 31.90, dr: 0.750 },
  { yr: 2024, name: '2024 (降息延後長債再跌)', yEnd: 4.78, yPeak: 4.95, igOasPeak: 1.15, fxEnd: 32.78, fxWorst: 31.60, dr: 0.875 },
  { yr: 2025, name: '2025 (5月台幣急升風暴)',  yEnd: 4.90, yPeak: 5.05, igOasPeak: 1.20, fxEnd: 30.40, fxWorst: 29.90, dr: 0.875 }
];

function renderBacktest(m) {
  const startEl = $('bt-start');
  if (!startEl) return;
  const startYr = parseInt(startEl.value, 10) || 2020;
  const idx0 = HIST_YEARS.findIndex(x => x.yr === startYr);
  const path = HIST_YEARS.slice(idx0 >= 0 ? idx0 : 0);
  const h0 = path[0], p = m.p, feeR = p.fee / 100;

  let minMr = Infinity, worstYr = h0.yr, maxGapRepay = 0, maxSafePltv = 60, worstCf = Infinity;
  const rowsHtml = path.map((h, i) => {
    const dyEnd = (h.yEnd - h0.yEnd) / 100, fxEndF = h.fxEnd / h0.fxEnd;
    const dyPeak = (h.yPeak - h0.yEnd) / 100, fxWorstF = h.fxWorst / h0.fxEnd;
    const dOas2Peak = Math.max(0, (h.igOasPeak - h0.igOasPeak) / 100);
    const y0_1 = h0.yEnd / 100, y0_2 = (h0.yEnd + h0.igOasPeak) / 100;

    const v1End = m.bond1 * (1 + priceChg(p.d1, dyEnd, y0_1)) * fxEndF;
    const f1Worst = (1 + priceChg(p.d1, dyPeak, y0_1)) * fxWorstF;
    const f2Worst = (1 + priceChg(p.d2, dyPeak + dOas2Peak, y0_2)) * fxWorstF;
    const v1Worst = m.bond1 * f1Worst, v2Worst = m.bond2 * f2Worst;
    const collatWorst = p.pcollat ? (v1Worst + v2Worst) : v1Worst;

    // 精確計算該年「不觸發 130% 之安全質押成數上限」（支援 pcollat 整戶擔保品公式）
    let safeYr;
    if (!p.pcollat) {
      safeYr = (f1Worst / MR_CALL) * 100;
    } else {
      const denom = MR_CALL - f2Worst / (1 + feeR);
      safeYr = denom <= 0 ? 60 : (f1Worst / denom) * 100;
    }
    if (safeYr < maxSafePltv) maxSafePltv = safeYr;

    const mrWorst = (p.pon && m.pledge > 0) ? collatWorst / m.pledge : Infinity;
    if (mrWorst < minMr) { minMr = mrWorst; worstYr = h.yr; }
    const gapR = (p.pon && m.pledge > 0 && mrWorst < MR_CALL) ? Math.max(0, m.pledge - collatWorst / MR_TARGET) : 0;
    if (gapR > maxGapRepay) maxGapRepay = gapR;

    // v2.3 實質納入台灣央行升息 (h.dr - h0.dr) 與匯率 (fxEndF) 計算當年月淨現金流
    const drDelta = Math.max(0, h.dr - h0.dr);
    const mortYr = m.loan > 0 ? pmt(m.loan, p.mrate + drDelta, m.amortYears) : 0;
    const pintYr = m.pledge * (p.prate + drDelta) / 1200;
    const incYr = (m.bond1 * p.y1 + m.bond2 * p.y2) / 1200 * fxEndF;
    const netCfYr = m.base.rent + incYr - mortYr - pintYr - (m.holdYear / 12);
    if (netCfYr < worstCf) worstCf = netCfYr;

    const st = !p.pon || m.pledge <= 0 ? ['未質押', 'text-slate-400']
      : mrWorst < MR_CALL ? [`追繳 (還${wan(gapR)})`, 'text-rose-400 font-bold']
      : mrWorst < MR_WARN ? ['預警 (<140%)', 'text-amber-300'] : ['安全過關', 'text-emerald-400'];
    const mrTxt = !p.pon || m.pledge <= 0 ? '-' : pct(mrWorst * 100);
    return `<tr>
      <td class="text-slate-200 font-semibold">${h.name}${drDelta > 0 ? ` <span class="text-rose-400 text-[10px]">(+${drDelta.toFixed(3)}%)</span>` : ''}</td>
      <td class="text-right text-slate-300">${h.yEnd.toFixed(2)}% <span class="text-slate-500">(${h.yPeak.toFixed(2)}%)</span></td>
      <td class="text-right text-slate-300">${h.fxEnd.toFixed(1)} <span class="text-slate-500">(${h.fxWorst.toFixed(1)})</span></td>
      <td class="text-right ${v1End >= m.bond1 ? 'text-emerald-400' : 'text-rose-400'}">${wan(v1End)} ${i === 0 ? '' : `(${pct((v1End / m.bond1 - 1) * 100, 0)})`}</td>
      <td class="text-right ${color(netCfYr)}">${sgn(netCfYr)}</td>
      <td class="text-right font-bold ${st[1]}">${mrTxt}</td>
      <td class="text-right ${st[1]}">${st[0]}</td>
    </tr>`;
  }).join('');
  $('bt-body').innerHTML = rowsHtml;

  maxSafePltv = Math.min(60, Math.max(0, maxSafePltv));
  const survived = !p.pon || m.pledge <= 0 || minMr >= MR_CALL;
  $('bt-summary').innerHTML = `
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">歷史盤中最低維持率</div>
      <div class="text-sm font-black mono mt-0.5 ${survived ? 'text-emerald-400' : 'text-rose-400'}">${!p.pon || m.pledge <= 0 ? '未質押' : `${pct(minMr * 100)} (${worstYr}年)`}</div>
    </div>
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">債災最差月現金流 / 追繳狀態</div>
      <div class="text-xs font-black mono mt-0.5 ${survived && worstCf >= 0 ? 'text-emerald-400' : 'text-rose-400'}">${sgn(worstCf)} • ${survived ? '0 追繳' : `缺${wan(maxGapRepay)}`}</div>
    </div>
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">抗債災安全質押上限 (${p.pcollat ? '整戶' : '僅一層'})</div>
      <div class="text-sm font-black mono mt-0.5 text-amber-300">≤ ${pct(maxSafePltv, 1)} <span class="text-[10px] text-slate-400">(現 ${p.pltv}%)</span></div>
    </div>`;
}

// ===================== Phase 3：500 路徑蒙地卡羅隨機壓力模擬（v2.3：季度步長 + 隨機漫步匯率 + 真實強制減倉 + 剩餘本金重算） =====================
function renderMonteCarlo(m) {
  const kpiBox = $('mc-kpis'), infoBox = $('mc-info');
  if (!kpiBox || !infoBox) return;
  const p = m.p, N = p.myears, G = m.grace, PATHS = 500, STEPS_PER_YR = 4;
  const dt = 1 / STEPS_PER_YR;
  const syQ = ((p.mcsy || 85) / 10000) * Math.sqrt(dt);
  const sfxQ = ((p.mcsfx || 6.0) / 100) * Math.sqrt(dt);
  const sOasQ = 0.0055 * Math.sqrt(dt); // 投等債信用利差年化波動 55bp
  const phiY = Math.pow(0.85, dt);      // 溫和均值回歸（半衰期 ~4.3 年）
  const phiOas = Math.pow(0.70, dt);
  const cashRate = (p.cashr || 0) / 100;
  const y1Dec = p.y1 / 100, y2Dec = p.y2 / 100;

  let s = mcSeed >>> 0;
  const rand = () => { s += 0x6D2B79F5; let t = Math.imul(s ^ (s >>> 15), 1 | s); t ^= t + Math.imul(t ^ (t >>> 7), 61 | t); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const randn = () => { const u1 = Math.max(1e-9, rand()), u2 = rand(); return Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2); };

  const nwU = lastRows[lastRows.length - 1].nwU;
  let callCnt = 0, exCnt = 0, winCnt = 0;
  const endNws = [];

  for (let i = 0; i < PATHS; i++) {
    let dyCum = 0, fxLog = 0, oas2Cum = 0;
    let curBond1 = m.bond1, curBond2 = m.bond2, curPledge = m.pledge;
    let bal = m.loan, cashPool = m.reserve, called = false, exhausted = false;

    for (let y = 1; y <= N; y++) {
      let fxFactor = 1, v1Usd = curBond1, v2Usd = curBond2, v1Twd = curBond1, v2Twd = curBond2;

      // 季度步長（每年 4 次檢查盤中維持率與強制減倉）
      for (let qIdx = 0; qIdx < STEPS_PER_YR; qIdx++) {
        // 15% 機率發生 2025/5 型「美債殖利率上行＋台幣急升」負相關危機體制反轉
        const rho = rand() < 0.15 ? -0.35 : 0.25;
        const z1 = randn(), z2 = rho * z1 + Math.sqrt(1 - rho * rho) * randn(), z3 = randn();
        dyCum = Math.max(-0.035, Math.min(0.065, phiY * dyCum + syQ * z1));
        // 真實幾何隨機漫步匯率（無人工拉回偏誤，僅在極端貨幣危機邊界 -40%~+65% 截斷）
        fxLog = Math.max(-0.51, Math.min(0.50, fxLog - 0.5 * sfxQ * sfxQ + sfxQ * z2));
        oas2Cum = Math.max(-0.008, Math.min(0.045, phiOas * oas2Cum + sOasQ * (0.35 * z1 + 0.93 * z3)));

        fxFactor = Math.exp(fxLog);
        const f1Usd = 1 + priceChg(p.d1, dyCum, y1Dec);
        const f2Usd = 1 + priceChg(p.d2, dyCum + oas2Cum, y2Dec);
        v1Usd = curBond1 * f1Usd;
        v2Usd = curBond2 * f2Usd;
        v1Twd = v1Usd * fxFactor;
        v2Twd = v2Usd * fxFactor;

        // 觸發 <130% 追繳：真實模擬 T+3 強制減倉至 166.7% 並永久鎖定市場低點虧損！
        if (p.pon && curPledge > 0) {
          const collat = p.pcollat ? (v1Twd + v2Twd) : v1Twd;
          if (collat / curPledge < MR_CALL) {
            called = true;
            if (!p.pcollat) {
              // 優先賣出未質押之第二層投等債償還質押借款至 MR_TARGET
              const needRepay = Math.max(0, curPledge - v1Twd / MR_TARGET);
              const sellV2 = Math.min(v2Twd, needRepay);
              if (v2Twd > 0 && sellV2 > 0) {
                curBond2 *= Math.max(0, 1 - sellV2 / v2Twd);
                curPledge -= sellV2;
                v2Usd = curBond2 * f2Usd; v2Twd = v2Usd * fxFactor;
              }
              // 若賣光二層仍不足，被迫賣出一層擔保品（賣出擔保品同時降分子與分母）
              if (curPledge > 0 && v1Twd / curPledge < MR_TARGET) {
                const needLiquidate = Math.min(v1Twd, (MR_TARGET * curPledge - v1Twd) / (MR_TARGET - 1));
                const frac = v1Twd > 0 ? Math.min(1, needLiquidate / v1Twd) : 1;
                curBond1 *= (1 - frac);
                curPledge = Math.max(0, curPledge - v1Twd * frac);
                v1Usd = curBond1 * f1Usd; v1Twd = v1Usd * fxFactor;
              }
            } else {
              // 二層已併入整戶擔保品：等比例強制處分擔保品償債至 166.7%
              const needLiquidate = Math.min(collat, (MR_TARGET * curPledge - collat) / (MR_TARGET - 1));
              const frac = collat > 0 ? Math.min(1, needLiquidate / collat) : 1;
              curBond1 *= (1 - frac);
              curBond2 *= (1 - frac);
              curPledge = Math.max(0, curPledge - collat * frac);
              v1Usd = curBond1 * f1Usd; v2Usd = curBond2 * f2Usd;
              v1Twd = v1Usd * fxFactor; v2Twd = v2Usd * fxFactor;
            }
          }
        }
      }

      // 台灣央行機動利率傳導與正確「當期剩餘本金 × 剩餘年期」重算本息攤還
      const rateAdd = Math.max(0, dyCum * 35);
      const annRate = p.mrate + rateAdd;
      const mRate = annRate / 1200;
      const inGrace = y <= G;
      const remYears = Math.max(1, N - y + 1);
      const pay = inGrace ? (bal * mRate) : (bal > 0 ? pmt(bal, annRate, remYears) : 0);
      if (!inGrace && bal > 0) {
        for (let k = 0; k < 12; k++) { const intr = bal * mRate; bal = Math.max(0, bal - (pay - intr)); }
      }

      const g = Math.pow(1 + p.rentg / 100, y - 1), rentY = p.rent * (12 - p.vac) * g;
      const holdY = m.hold.htax + m.hold.ltax + rentY * (1 - p.rexp / 100) * p.marg + m.hold.other;

      // v2.3 換債配息按當期美元市值計算
      const w1 = (p.yroll && p.d1 > 0) ? (1 - Math.exp(-y / p.d1)) : 0;
      const w2 = (p.yroll && p.d2 > 0) ? (1 - Math.exp(-y / p.d2)) : 0;
      const newY1 = Math.max(0, p.y1 + dyCum * 100);
      const newY2 = Math.max(0, p.y2 + (dyCum + oas2Cum) * 100);
      const inc1Usd = (1 - w1) * (curBond1 * p.y1 / 100) + w1 * (v1Usd * newY1 / 100);
      const inc2Usd = (1 - w2) * (curBond2 * p.y2 / 100) + w2 * (v2Usd * newY2 / 100);
      const incY = (inc1Usd + inc2Usd) * fxFactor;

      const pintY = curPledge * (p.prate + rateAdd) / 100;
      const poolInt = cashPool >= 0 ? (cashPool * cashRate) : (cashPool * (p.prate + rateAdd) / 100);
      cashPool += poolInt + rentY + incY - pay * 12 - pintY - holdY;
      if (cashPool < 0) exhausted = true;

      if (y === N) {
        const hv = m.house * Math.pow(1 + p.houseg / 100, y);
        const nwEnd = hv + v1Twd + v2Twd + cashPool - bal - curPledge;
        endNws.push(nwEnd);
        if (nwEnd > nwU) winCnt++;
      }
    }
    if (called) callCnt++;
    if (exhausted) exCnt++;
  }

  endNws.sort((a, b) => a - b);
  const q = pTile => endNws[Math.min(PATHS - 1, Math.floor(PATHS * pTile))];
  const p10 = q(0.10), p25 = q(0.25), p50 = q(0.50), p75 = q(0.75), p90 = q(0.90);
  const callPct = callCnt / PATHS * 100, exPct = exCnt / PATHS * 100, winPct = winCnt / PATHS * 100;

  kpiBox.innerHTML = `
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">觸發 &lt;130% 追繳機率</div>
      <div class="text-sm font-black mono mt-0.5 ${callPct <= 5 ? 'text-emerald-400' : callPct <= 25 ? 'text-amber-300' : 'text-rose-400'}">${!p.pon || m.pledge <= 0 ? '0.0%' : pct(callPct, 1)}</div>
    </div>
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">準備金耗盡機率</div>
      <div class="text-sm font-black mono mt-0.5 ${exPct <= 10 ? 'text-emerald-400' : exPct <= 40 ? 'text-amber-300' : 'text-rose-400'}">${pct(exPct, 1)}</div>
    </div>
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">勝過「只買房」勝率</div>
      <div class="text-sm font-black mono mt-0.5 ${winPct >= 60 ? 'text-emerald-400' : winPct >= 40 ? 'text-amber-300' : 'text-rose-400'}">${pct(winPct, 1)}</div>
    </div>
    <div class="bg-slate-950/60 border border-slate-800 rounded-lg p-2">
      <div class="text-[10px] text-slate-400">期末淨值中位數 P50</div>
      <div class="text-sm font-black mono mt-0.5 text-blue-400">${wan(p50)}</div>
    </div>`;

  infoBox.innerHTML =
    line(`P10（悲觀 10% 分位）→ P90（樂觀 90% 分位）`, `${wan(p10)} ～ ${wan(p90)}`, 'text-slate-200') +
    line(`P25 ～ P75（四分位區間）`, `${wan(p25)} ～ ${wan(p75)}`, 'text-slate-300') +
    line(`中位數 P50 相對「只買房收租（${wan(nwU)}）」超額淨值`, sgnWan(p50 - nwU), color(p50 - nwU)) +
    line(`悲觀 P10 相對「只買房收租」超額淨值`, sgnWan(p10 - nwU), color(p10 - nwU)) +
    `<p class="text-[10px] text-slate-500 pt-0.5">註：v2.3 採季度步長 500 路徑、真實隨機漫步匯率、15% 負相關黑天鵝、二層 IG 利差波動、觸發 &lt;130% 強制減倉至 166.7% 並以剩餘本金重算機動房貸。</p>`;
}

// ===================== 來源 Dashboard =====================
const LEVEL = { law: ['法規條文', 'text-emerald-300 border-emerald-600/40'], official: ['官方資料', 'text-sky-300 border-sky-600/40'],
  practice: ['實務慣例', 'text-amber-300 border-amber-600/40'], model: ['模型假設', 'text-slate-300 border-slate-600/40'] };
function renderDashboard() {
  $('src-body').innerHTML = SOURCES.map(([t, rule, links, lv], i) => `<tr><td class="mono text-slate-500">${i + 1}</td>
    <td class="font-semibold text-slate-200 whitespace-nowrap">${t}</td><td class="text-slate-300">${rule}</td>
    <td>${links.map(([n, u]) => `<a href="${u}" target="_blank" rel="noopener" class="block text-blue-400 hover:underline">${n} ↗</a>`).join('')}</td>
    <td><span class="badge ${LEVEL[lv][1]}">${LEVEL[lv][0]}</span></td></tr>`).join('');
  $('asm-body').innerHTML = ASSUMPTIONS.map(([a, v, s]) => `<tr><td class="text-slate-200">${a}</td><td class="mono text-slate-300">${v}</td><td class="text-slate-400">${s}</td></tr>`).join('');
  $('fix-body').innerHTML = FIXES.map(([a, b], i) => `<tr><td class="mono text-slate-500">${i + 1}</td><td class="text-rose-300">${a}</td><td class="text-emerald-300">${b}</td></tr>`).join('');
  $('pdf-body').innerHTML = PDF_ISSUES.map(x => `<li>${x}</li>`).join('');
  $('rules').innerHTML = RULES.map(([ic, c, t, d]) => `<div class="card space-y-2"><div class="text-xs font-bold ${c} flex items-center gap-1.5">
    <i data-lucide="${ic}" class="w-4 h-4"></i>${t}</div><p class="text-[11.5px] text-slate-400 leading-relaxed">${d}</p></div>`).join('');
}

// ===================== 情境 / 熱力圖切換 / 儲存分享 / 匯出 =====================
const SCENARIOS = { base: [0, 0, 0, 0], y2022: [250, 80, 16, 0.75], y2025: [0, 20, -7, 0], double: [150, 120, -8, 1.0] };
document.querySelectorAll('[data-scn]').forEach(btn => btn.addEventListener('click', () => {
  const [dy, doas2, fx, dr] = SCENARIOS[btn.dataset.scn];
  $('dy').value = dy; $('doas2').value = doas2; $('fx').value = fx; $('dr').value = dr;
  render();
}));

document.querySelectorAll('.hm-btn').forEach(btn => btn.addEventListener('click', () => {
  hmMode = btn.dataset.hm;
  document.querySelectorAll('.hm-btn').forEach(b => b.classList.toggle('border-blue-500', b === btn));
  document.querySelectorAll('.hm-btn').forEach(b => b.classList.toggle('text-blue-300', b === btn));
  render();
}));

$('btn-csv').addEventListener('click', () => {
  const head = '年,淨值_基準,淨值_只買房對照,淨值_壓力,剩餘房貸_基準,累積現金_基準,累積現金_壓力\n';
  const body = lastRows.map(r => [r.y, r.nwB, r.nwU, r.nwS, r.balB, r.cumB, r.cumS].map(v => Math.round(v)).join(',')).join('\n');
  const blob = new Blob(['\ufeff' + head + body], { type: 'text/csv;charset=utf-8' });
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = 'carry_model_v23_projection.csv'; a.click();
});

IDS.forEach(id => {
  const el = $(id);
  if (!el) return;
  DEFAULTS[id] = el.type === 'checkbox' ? el.checked : parseFloat(el.value);
  el.addEventListener('input', render); el.addEventListener('change', render);
});

// 載入 URL Query 或 LocalStorage 記憶參數（相容舊版 v21 key）
(function restoreParams() {
  const qs = new URLSearchParams(location.search);
  let loaded = false;
  if (qs.has('house') || qs.has('ltv')) {
    IDS.forEach(id => {
      if (!qs.has(id)) return;
      const el = $(id); if (!el) return;
      if (el.type === 'checkbox') el.checked = qs.get(id) === '1' || qs.get(id) === 'true';
      else el.value = qs.get(id);
      loaded = true;
    });
  }
  if (!loaded) {
    try {
      const saved = JSON.parse(localStorage.getItem('carry_model_v23_params') || localStorage.getItem('carry_model_v21_params') || 'null');
      if (saved && typeof saved === 'object') {
        IDS.forEach(id => {
          if (!(id in saved)) return;
          const el = $(id); if (!el) return;
          if (el.type === 'checkbox') el.checked = !!saved[id];
          else el.value = saved[id];
        });
      }
    } catch (_) {}
  }
})();

$('btn-reset').addEventListener('click', () => {
  try {
    localStorage.removeItem('carry_model_v23_params');
    localStorage.removeItem('carry_model_v21_params');
  } catch (_) {}
  try { if (location.search) history.replaceState(null, '', location.pathname); } catch (_) {}
  IDS.forEach(id => {
    const el = $(id); if (!el) return;
    if (el.type === 'checkbox') el.checked = DEFAULTS[id];
    else el.value = DEFAULTS[id];
  });
  render();
});

$('btn-share').addEventListener('click', () => {
  const p = readInputs(true);
  const qs = new URLSearchParams();
  IDS.forEach(id => { qs.set(id, typeof p[id] === 'boolean' ? (p[id] ? '1' : '0') : p[id]); });
  const baseUrl = location.href.split('?')[0].split('#')[0];
  const url = `${baseUrl}?${qs.toString()}`;
  try { history.replaceState(null, '', `?${qs.toString()}`); } catch (_) {}
  const done = () => {
    const btn = $('btn-share'); const orig = btn.innerHTML;
    btn.innerHTML = '✅ 已複製連結';
    setTimeout(() => { btn.innerHTML = orig; lucide.createIcons(); }, 1800);
  };
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(url).then(done).catch(() => {
      const ta = document.createElement('textarea'); ta.value = url; document.body.appendChild(ta); ta.select(); document.execCommand('copy'); document.body.removeChild(ta); done();
    });
  } else {
    const ta = document.createElement('textarea'); ta.value = url; document.body.appendChild(ta); ta.select(); document.execCommand('copy'); document.body.removeChild(ta); done();
  }
});

if ($('bt-start')) $('bt-start').addEventListener('change', render);
if ($('btn-mc')) $('btn-mc').addEventListener('click', () => { mcSeed = (mcSeed + 104729) >>> 0; render(); });

renderDashboard();
render();

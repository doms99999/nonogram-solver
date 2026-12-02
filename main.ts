import { readFileSync, writeFileSync, mkdirSync, readdirSync, existsSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
function parsePuzzle(text) {
  const ls = text.split('\n').map(s => s.trim()).filter(s => s.length > 0);
  const [W, H] = ls[0].split(/\s+/).map(Number);
  if (!(W >= 1 && H >= 1 && W <= 500 && H <= 500)) throw new Error('bad dims');
  const pc = s => { const a = s.split(/\s+/).map(Number); return a.length === 1 && a[0] === 0 ? [] : a; };
  const rows = [], cols = [];
  for (let i = 0; i < H; i++) rows.push(pc(ls[1 + i]));
  for (let i = 0; i < W; i++) cols.push(pc(ls[1 + H + i]));
  return { W, H, rows, cols };
}
function buildLine(cells, clue) {
  const L = cells.length, k = clue.length, off = [0];
  for (let j = 0; j < k; j++) off.push(off[j] + clue[j] + 1);
  const S = off[k] + 1, tE = new Int32Array(S).fill(-1), tF = new Int32Array(S).fill(-1), accept = new Uint8Array(S);
  const needB = new Int32Array(S), needA = new Int32Array(S);
  if (k === 0) { tE[0] = 0; accept[0] = 1; }
  else {
    for (let j = 0; j < k; j++) {
      tE[off[j]] = off[j];
      for (let r = 0; r < clue[j]; r++) tF[off[j] + r] = off[j] + r + 1;
      tE[off[j] + clue[j]] = off[j + 1];
      for (let r = 0; r <= clue[j]; r++) { needB[off[j] + r] = off[j] + r; needA[off[j] + r] = clue[j] - r + off[k] - off[j + 1]; }
    }
    tE[off[k]] = off[k]; accept[off[k]] = 1; accept[off[k - 1] + clue[k - 1]] = 1;
    needB[off[k]] = off[k]; needA[off[k]] = 0;
  }
  const sLo = new Int32Array(L + 1), sHi = new Int32Array(L + 1);
  for (let i = 0; i <= L; i++) {
    let lo = 0; while (lo < S && needA[lo] > L - i) lo++;
    let hi = S - 1; while (hi >= 0 && needB[hi] > i) hi--;
    sLo[i] = lo; sHi[i] = hi;
  }
  return { cells, clue, L, S, tE, tF, accept, sLo, sHi };
}
class Solver {
  constructor(p) {
    this.p = p; this.N = p.W * p.H; this.lines = [];
    for (let r = 0; r < p.H; r++) { const c = new Int32Array(p.W); for (let i = 0; i < p.W; i++) c[i] = r * p.W + i; this.lines.push(buildLine(c, p.rows[r])); }
    for (let c = 0; c < p.W; c++) { const cl = new Int32Array(p.H); for (let i = 0; i < p.H; i++) cl[i] = i * p.W + c; this.lines.push(buildLine(cl, p.cols[c])); }
    this.grid = new Int8Array(this.N); this.baseGrid = null;
    this.work = 0; this.cap = 0; this.solvedFlag = false; this.dead = false; this.started = false;
    this.stack = []; this.flips = 0; this.attempt = 0; this.coreIters = 0; this.coreOuts = 0; this.deepTried = false;
    this.params = [{ thr: 0.999, batchPct: 0.04, alpha: 0.55 }, { thr: 0.9995, batchPct: 0.02, alpha: 0.5 }, { thr: 0.995, batchPct: 0.06, alpha: 0.6 }, { thr: 0.9999, batchPct: 0.01, alpha: 0.45 }];
    this.belief = new Float64Array(this.N).fill(0.5);
    this.mR = new Float64Array(this.N).fill(0.5); this.mC = new Float64Array(this.N).fill(0.5);
    const maxL = Math.max(p.W, p.H); let maxS = 0; for (const l of this.lines) maxS = Math.max(maxS, l.S);
    this.pin = new Float64Array(maxL); this.marg = new Float64Array(maxL); this.forced = new Int8Array(maxL);
    this.fwdB = new Uint8Array((maxL + 1) * maxS); this.bwdB = new Uint8Array((maxL + 1) * maxS);
    this.fwdF = new Float64Array((maxL + 1) * maxS); this.bwdF = new Float64Array((maxL + 1) * maxS);
    this.pendingDirty = null; this.coreCdcl = null; this.coreSnap = null; this.decCdcl = null;
    this.coreClauses = []; this.lastCoreKey = null; this.flipState = new Map(); this.snapsValid = true;
  }
  lineDP(line, grid, mode) {
    const { cells, L, S, tE, tF, accept, sLo, sHi } = line;
    this.work += L * S;
    if (mode === 0) {
      const fwd = this.fwdB, bwd = this.bwdB;
      fwd.fill(0, 0, (L + 1) * S); bwd.fill(0, 0, (L + 1) * S); fwd[0] = 1;
      for (let i = 0; i < L; i++) {
        const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
        for (let s = sLo[i]; s <= sHi[i]; s++) {
          if (!fwd[base + s]) continue;
          const se = tE[s], sf = tF[s];
          if (g !== F && se >= 0) fwd[nb + se] = 1;
          if (g !== E && sf >= 0) fwd[nb + sf] = 1;
        }
      }
      let any = false;
      for (let s = sLo[L]; s <= sHi[L]; s++) if (accept[s] && fwd[L * S + s]) any = true;
      if (!any) return false;
      for (let s = 0; s < S; s++) if (accept[s]) bwd[L * S + s] = 1;
      for (let i = L - 1; i >= 0; i--) {
        const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
        for (let s = sLo[i]; s <= sHi[i]; s++) {
          const se = tE[s], sf = tF[s];
          if (g !== F && se >= 0 && bwd[nb + se]) bwd[base + s] = 1;
          else if (g !== E && sf >= 0 && bwd[nb + sf]) bwd[base + s] = 1;
        }
      }
      for (let i = 0; i < L; i++) {
        const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
        let canF = false, canE = false;
        for (let s = sLo[i]; s <= sHi[i]; s++) {
          if (!fwd[base + s]) continue;
          const se = tE[s], sf = tF[s];
          if (g !== F && se >= 0 && bwd[nb + se]) canE = true;
          if (g !== E && sf >= 0 && bwd[nb + sf]) canF = true;
          if (canF && canE) break;
        }
        this.forced[i] = canF && canE ? U : canF ? F : E;
      }
      return true;
    }
    const fwd = this.fwdF, bwd = this.bwdF;
    fwd.fill(0, 0, (L + 1) * S); bwd.fill(0, 0, (L + 1) * S); fwd[0] = 1;
    for (let i = 0; i < L; i++) {
      const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
      const wF = g === E ? 0 : g === F ? 1 : this.pin[i], wE = g === F ? 0 : g === E ? 1 : 1 - this.pin[i];
      let mx = 0;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const v = fwd[base + s]; if (v === 0) continue;
        const se = tE[s], sf = tF[s];
        if (se >= 0 && wE > 0) fwd[nb + se] += v * wE;
        if (sf >= 0 && wF > 0) fwd[nb + sf] += v * wF;
      }
      for (let s = sLo[i + 1]; s <= sHi[i + 1]; s++) if (fwd[nb + s] > mx) mx = fwd[nb + s];
      if (mx === 0) return false;
      const inv = 1 / mx;
      for (let s = sLo[i + 1]; s <= sHi[i + 1]; s++) fwd[nb + s] *= inv;
    }
    let Z = 0;
    for (let s = sLo[L]; s <= sHi[L]; s++) if (accept[s]) Z += fwd[L * S + s];
    if (Z === 0) return false;
    for (let s = 0; s < S; s++) if (accept[s]) bwd[L * S + s] = 1;
    for (let i = L - 1; i >= 0; i--) {
      const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
      const wF = g === E ? 0 : g === F ? 1 : this.pin[i], wE = g === F ? 0 : g === E ? 1 : 1 - this.pin[i];
      let mx = 0;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const se = tE[s], sf = tF[s]; let v = 0;
        if (se >= 0 && wE > 0) v += wE * bwd[nb + se];
        if (sf >= 0 && wF > 0) v += wF * bwd[nb + sf];
        bwd[base + s] = v; if (v > mx) mx = v;
      }
      if (mx === 0) return false;
      const inv = 1 / mx;
      for (let s = sLo[i]; s <= sHi[i]; s++) bwd[base + s] *= inv;
    }
    for (let i = 0; i < L; i++) {
      const g = grid[cells[i]];
      if (g === F) { this.marg[i] = 1; continue; }
      if (g === E) { this.marg[i] = 0; continue; }
      const base = i * S, nb = (i + 1) * S;
      let num = 0, den = 0;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const fv = fwd[base + s]; if (fv === 0) continue;
        const se = tE[s], sf = tF[s];
        if (sf >= 0) num += fv * bwd[nb + sf];
        if (se >= 0) den += fv * bwd[nb + se];
      }
      const a = num * this.pin[i], b = den * (1 - this.pin[i]);
      this.marg[i] = a + b > 0 ? a / (a + b) : this.pin[i];
    }
    return true;
  }
  propagate(grid, dirty) {
    const NL = this.lines.length, inq = new Uint8Array(NL), queue = [];
    if (dirty) { for (let l = 0; l < NL; l++) if (dirty[l]) { inq[l] = 1; queue.push(l); } }
    else { for (let l = 0; l < NL; l++) { inq[l] = 1; queue.push(l); } }
    let head = 0;
    while (head < queue.length) {
      if (this.work > this.cap) return 'out';
      const li = queue[head++]; inq[li] = 0;
      const line = this.lines[li];
      for (let i = 0; i < line.L; i++) this.pin[i] = 0.5;
      if (!this.lineDP(line, grid, 0)) return 'contradiction';
      for (let i = 0; i < line.L; i++) {
        const c = line.cells[i], f = this.forced[i];
        if (f !== U && grid[c] === U) {
          grid[c] = f;
          const rl = (c / this.p.W) | 0, cl = this.p.H + (c % this.p.W);
          if (!inq[rl]) { inq[rl] = 1; queue.push(rl); }
          if (!inq[cl]) { inq[cl] = 1; queue.push(cl); }
        }
      }
    }
    for (let i = 0; i < this.N; i++) if (grid[i] === U) return 'stuck';
    return 'solved';
  }
  verify(grid) {
    for (const line of this.lines) {
      for (let i = 0; i < line.L; i++) this.pin[i] = 0.5;
      if (!this.lineDP(line, grid, 0)) return false;
      for (let i = 0; i < line.L; i++) {
        const g = grid[line.cells[i]];
        if (g === U) return false;
        if (this.forced[i] !== U && this.forced[i] !== g) return false;
      }
    }
    return true;
  }
  computeBeliefs(grid) {
    for (let i = 0; i < this.N; i++) {
      if (grid[i] === F) this.belief[i] = 1;
      else if (grid[i] === E) this.belief[i] = 0;
      else { const a = this.mR[i] * this.mC[i], b = (1 - this.mR[i]) * (1 - this.mC[i]); this.belief[i] = a / (a + b); }
    }
  }
  bp(grid, seed, maxUpdates) {
    const NL = this.lines.length, H = this.p.H, EPS = 1e-6;
    const alpha = this.params[this.attempt % this.params.length].alpha;
    for (let i = 0; i < this.N; i++) {
      if (grid[i] === F) { this.mR[i] = 1 - EPS; this.mC[i] = 1 - EPS; }
      else if (grid[i] === E) { this.mR[i] = EPS; this.mC[i] = EPS; }
      else if (!seed) { this.mR[i] = 0.5; this.mC[i] = 0.5; }
    }
    const inq = new Uint8Array(NL), queue = [];
    const push = l => { if (!inq[l]) { inq[l] = 1; queue.push(l); } };
    if (seed) for (const l of seed) push(l); else for (let l = 0; l < NL; l++) push(l);
    let head = 0, updates = 0;
    while (head < queue.length && updates < maxUpdates) {
      if (this.work > this.cap) return false;
      const li = queue[head++]; inq[li] = 0; updates++;
      const line = this.lines[li], mIn = li < H ? this.mC : this.mR, mOut = li < H ? this.mR : this.mC;
      for (let i = 0; i < line.L; i++) this.pin[i] = mIn[line.cells[i]];
      if (!this.lineDP(line, grid, 1)) return false;
      for (let i = 0; i < line.L; i++) {
        const c = line.cells[i];
        if (grid[c] !== U) continue;
        let mg = this.marg[i]; mg = mg < EPS ? EPS : mg > 1 - EPS ? 1 - EPS : mg;
        let inn = mIn[c]; inn = inn < EPS ? EPS : inn > 1 - EPS ? 1 - EPS : inn;
        const odds = (mg / (1 - mg)) / (inn / (1 - inn)), raw = odds / (1 + odds), old = mOut[c];
        let nv = alpha * raw + (1 - alpha) * old;
        nv = nv < EPS ? EPS : nv > 1 - EPS ? 1 - EPS : nv;
        mOut[c] = nv;
        if (Math.abs(nv - old) > 1e-4) push(li < H ? H + (c % this.p.W) : (c / this.p.W) | 0);
      }
    }
    this.computeBeliefs(grid);
    return true;
  }
  bpFull(grid) {
    const H = this.p.H, EPS = 1e-6;
    const runs = [{ alpha: 0.5, jitter: this.attempt * 13 }, { alpha: 0.35, jitter: 1 + this.attempt * 29 }];
    const beliefs = [];
    for (let r = 0; r < runs.length; r++) {
      const { alpha, jitter } = runs[r];
      for (let i = 0; i < this.N; i++) {
        if (grid[i] === F) { this.mR[i] = 1 - EPS; this.mC[i] = 1 - EPS; }
        else if (grid[i] === E) { this.mR[i] = EPS; this.mC[i] = EPS; }
        else if (jitter === 0) { this.mR[i] = 0.5; this.mC[i] = 0.5; }
        else { const h = (((i * 2654435761 + jitter * 40503) >>> 0) % 1000) / 1000; this.mR[i] = 0.4 + 0.2 * h; this.mC[i] = 0.6 - 0.2 * h; }
      }
      const NL = this.lines.length, inq = new Uint8Array(NL), queue = [];
      for (let l = 0; l < NL; l++) { inq[l] = 1; queue.push(l); }
      let head = 0, updates = 0;
      const maxUpdates = NL * 160;
      while (head < queue.length && updates < maxUpdates) {
        if (this.work > this.cap) return false;
        const li = queue[head++]; inq[li] = 0; updates++;
        const line = this.lines[li], mIn = li < H ? this.mC : this.mR, mOut = li < H ? this.mR : this.mC;
        for (let i = 0; i < line.L; i++) this.pin[i] = mIn[line.cells[i]];
        if (!this.lineDP(line, grid, 1)) return false;
        for (let i = 0; i < line.L; i++) {
          const c = line.cells[i];
          if (grid[c] !== U) continue;
          let mg = this.marg[i]; mg = mg < EPS ? EPS : mg > 1 - EPS ? 1 - EPS : mg;
          let inn = mIn[c]; inn = inn < EPS ? EPS : inn > 1 - EPS ? 1 - EPS : inn;
          const odds = (mg / (1 - mg)) / (inn / (1 - inn)), raw = odds / (1 + odds), old = mOut[c];
          let nv = alpha * raw + (1 - alpha) * old;
          nv = nv < EPS ? EPS : nv > 1 - EPS ? 1 - EPS : nv;
          mOut[c] = nv;
          if (Math.abs(nv - old) > 5e-5) { const nl = li < H ? H + (c % this.p.W) : (c / this.p.W) | 0; if (!inq[nl]) { inq[nl] = 1; queue.push(nl); } }
        }
      }
      this.computeBeliefs(grid);
      beliefs.push(this.belief.slice());
      if (r === 0) { this.baseMR0 = this.mR.slice(); this.baseMC0 = this.mC.slice(); }
    }
    this.mR.set(this.baseMR0); this.mC.set(this.baseMC0);
    if (!this.agree) this.agree = new Float64Array(this.N);
    for (let i = 0; i < this.N; i++) {
      const b0 = beliefs[0][i], b1 = beliefs[1][i];
      this.belief[i] = b0;
      if (b0 >= 0.9999 && b1 >= 0.9999) this.agree[i] = Math.min(b0, b1);
      else if (b0 <= 0.0001 && b1 <= 0.0001) this.agree[i] = Math.max(b0, b1);
      else this.agree[i] = 0.5;
    }
    return true;
  }
  placements(line, grid, cap) {
    const { cells, L, S, tE, tF, accept, sLo, sHi } = line;
    const out = [], cur = new Int8Array(L);
    let nodes = 0;
    const rec = (i, s) => {
      if (out.length > cap || ++nodes > 6000) return;
      if (i === L) { if (accept[s]) out.push(cur.slice()); return; }
      const g = grid[cells[i]], se = tE[s], sf = tF[s];
      if (g !== F && se >= 0 && s >= sLo[i] && s <= sHi[i]) { cur[i] = E; rec(i + 1, se); }
      if (g !== E && sf >= 0 && s >= sLo[i] && s <= sHi[i]) { cur[i] = F; rec(i + 1, sf); }
    };
    rec(0, 0);
    this.work += nodes * 4;
    return out.length > cap || nodes > 6000 ? null : out;
  }
  countPlacements(line, grid, cap) {
    const { cells, L, S, tE, tF, accept, sLo, sHi } = line;
    const cnt = new Float64Array((L + 1) * S); cnt[0] = 1;
    for (let i = 0; i < L; i++) {
      const g = grid[cells[i]], base = i * S, nb = (i + 1) * S;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const v = cnt[base + s]; if (!v) continue;
        const se = tE[s], sf = tF[s];
        if (g !== F && se >= 0) cnt[nb + se] = Math.min(cap, cnt[nb + se] + v);
        if (g !== E && sf >= 0) cnt[nb + sf] = Math.min(cap, cnt[nb + sf] + v);
      }
    }
    this.work += L * S;
    let total = 0;
    for (let s = sLo[L]; s <= sHi[L]; s++) if (accept[s]) total = Math.min(cap, total + cnt[L * S + s]);
    return total;
  }
  vsidsDfs(sliceEnd) {
    if (!this.dfsAct) {
      this.dfsAct = new Float64Array(this.N); this.dfsPhase = new Int8Array(this.N);
      for (let c = 0; c < this.N; c++) { this.dfsAct[c] = 1 + 100 * Math.pow(Math.abs(this.baseBelief[c] - 0.5), 2); this.dfsPhase[c] = this.baseBelief[c] >= 0.5 ? F : E; }
      this.dfsVarInc = 1; this.dfsRestarts = 0;
    }
    for (const e of this.stack) this.dfsPhase[e.cell] = e.val;
    const grid = this.grid.slice(), trail = [], NL = this.lines.length;
    const lineVer = new Int32Array(NL), cacheVer = new Int32Array(NL).fill(-1), cacheContra = new Uint8Array(NL);
    const plcVer = new Int32Array(NL).fill(-1), plcCache = new Array(NL).fill(null);
    const frameOf = new Int32Array(this.N).fill(-1);
    const stack = [];
    const bumpVer = c => { lineVer[(c / this.p.W) | 0]++; lineVer[this.p.H + (c % this.p.W)]++; };
    const assign = (c, v) => { grid[c] = v; trail.push(c); this.dfsPhase[c] = v; bumpVer(c); frameOf[c] = stack.length - 1; };
    const undo = mark => { while (trail.length > mark) { const c = trail.pop(); grid[c] = U; bumpVer(c); } };
    const propTrail = dirty => {
      const inq = new Uint8Array(NL), queue = [];
      if (dirty) { for (let l = 0; l < NL; l++) if (dirty[l]) { inq[l] = 1; queue.push(l); } }
      else { for (let l = 0; l < NL; l++) { inq[l] = 1; queue.push(l); } }
      let head = 0;
      while (head < queue.length) {
        if (this.work > sliceEnd) return 'out';
        const li = queue[head++]; inq[li] = 0;
        if (cacheVer[li] === lineVer[li]) {
          if (cacheContra[li]) {
            const line = this.lines[li]; this._conflictLine = line;
            for (const c of line.cells) if (grid[c] !== U) this.dfsAct[c] += this.dfsVarInc;
            this.dfsVarInc /= 0.95;
            return 'contradiction';
          }
          continue;
        }
        const line = this.lines[li];
        for (let i = 0; i < line.L; i++) this.pin[i] = 0.5;
        if (!this.lineDP(line, grid, 0)) {
          cacheVer[li] = lineVer[li]; cacheContra[li] = 1; this._conflictLine = line;
          for (const c of line.cells) if (grid[c] !== U) this.dfsAct[c] += this.dfsVarInc;
          this.dfsVarInc /= 0.95;
          if (this.dfsVarInc > 1e100) { for (let i = 0; i < this.N; i++) this.dfsAct[i] *= 1e-100; this.dfsVarInc *= 1e-100; }
          return 'contradiction';
        }
        for (let i = 0; i < line.L; i++) {
          const c = line.cells[i], f = this.forced[i];
          if (f !== U && grid[c] === U) {
            assign(c, f);
            const rl = (c / this.p.W) | 0, cl = this.p.H + (c % this.p.W);
            if (!inq[rl]) { inq[rl] = 1; queue.push(rl); }
            if (!inq[cl]) { inq[cl] = 1; queue.push(cl); }
          }
        }
        cacheVer[li] = lineVer[li]; cacheContra[li] = 0;
      }
      return 'ok';
    };
    const luby = i => { let k = 1; while ((1 << k) - 1 < i) k++; return i === (1 << k) - 1 ? 1 << (k - 1) : luby(i - (1 << (k - 1)) + 1); };
    let conflicts = 0, budget = luby(this.dfsRestarts + 1) * 200;
    let st = propTrail(null);
    if (st === 'contradiction') { this.dfsExhausted = true; return false; }
    if (st === 'out') return false;
    const probeTop = () => {
      const cand = [];
      for (let c = 0; c < this.N; c++) if (grid[c] === U) cand.push(c);
      cand.sort((a, b) => this.dfsAct[b] - this.dfsAct[a]);
      let forcedAny = false;
      for (const c of cand.slice(0, 12)) {
        if (this.work > sliceEnd) return 'out';
        if (grid[c] !== U) continue;
        let forcedVal = U;
        for (const v of [F, E]) {
          const mark = trail.length;
          assign(c, v);
          const dirty = new Uint8Array(NL);
          dirty[(c / this.p.W) | 0] = 1; dirty[this.p.H + (c % this.p.W)] = 1;
          const pst = propTrail(dirty);
          undo(mark);
          if (pst === 'out') return 'out';
          if (pst === 'contradiction') { forcedVal = v === F ? E : F; break; }
        }
        if (forcedVal !== U) {
          assign(c, forcedVal); forcedAny = true;
          const dirty = new Uint8Array(NL);
          dirty[(c / this.p.W) | 0] = 1; dirty[this.p.H + (c % this.p.W)] = 1;
          const pst = propTrail(dirty);
          if (pst !== 'ok') return pst;
        }
      }
      return forcedAny ? 'forced' : 'ok';
    };
    let sinceProbe = 0;
    for (;;) {
      if (this.work > sliceEnd) return false;
      let unk = 0;
      for (let i = 0; i < this.N; i++) if (grid[i] === U) unk++;
      if (unk === 0) {
        if (this.verify(grid)) { this.grid.set(grid); this.solvedFlag = true; return true; }
        st = 'contradiction';
      } else if (sinceProbe >= 60) {
        sinceProbe = 0;
        const pst = probeTop();
        if (pst === 'out') return false;
        st = pst === 'contradiction' ? 'contradiction' : 'ok';
        if (st === 'ok') {
          unk = 0;
          for (let i = 0; i < this.N; i++) if (grid[i] === U) unk++;
          if (unk === 0 && this.verify(grid)) { this.grid.set(grid); this.solvedFlag = true; return true; }
        }
      }
      if (st === 'contradiction') {
        conflicts++; sinceProbe++;
        for (const fr of stack) for (const [c] of fr.options[fr.next]) this.dfsAct[c] += this.dfsVarInc * 0.5;
        if (conflicts >= budget) {
          this.dfsRestarts++; conflicts = 0; budget = luby(this.dfsRestarts + 1) * 200;
          undo(0); stack.length = 0;
          st = propTrail(null);
          if (st === 'out') return false;
          if (st === 'contradiction') { this.dfsExhausted = true; return false; }
          continue;
        }
        let cs = new Set();
        if (this._conflictLine) for (const c of this._conflictLine.cells) if (grid[c] !== U && frameOf[c] >= 0) cs.add(frameOf[c]);
        let advanced = false;
        while (stack.length) {
          if (!cs.size) cs.add(stack.length - 1);
          let target = -1;
          for (const f of cs) if (f > target && f < stack.length) target = f;
          if (target < 0) break;
          while (stack.length - 1 > target) {
            const fr = stack.pop();
            if (fr.cs) for (const f of fr.cs) if (f < target) cs.add(f);
          }
          const top = stack[target];
          undo(top.mark); top.next++;
          if (top.next < top.options.length) {
            top.cs = cs;
            const dirty = new Uint8Array(NL);
            for (const [c, v] of top.options[top.next]) {
              if (grid[c] === U) assign(c, v);
              dirty[(c / this.p.W) | 0] = 1; dirty[this.p.H + (c % this.p.W)] = 1;
            }
            st = propTrail(dirty); advanced = true; break;
          }
          if (top.cs) for (const f of top.cs) cs.add(f);
          cs.delete(target); stack.pop();
        }
        if (!advanced) { this.dfsExhausted = true; return false; }
        if (st === 'out') return false;
        continue;
      }
      let bestLine = null, bestU = Infinity;
      for (const line of this.lines) {
        let u = 0;
        for (const c of line.cells) if (grid[c] === U) u++;
        if (u > 0 && u < bestU) { bestU = u; bestLine = line; }
      }
      if (bestLine && bestU <= 40) {
        const cnt = this.countPlacements(bestLine, grid, 13);
        if (cnt === 0) { st = 'contradiction'; continue; }
        if (cnt > 12) bestLine = null;
      } else bestLine = null;
      if (this.work > sliceEnd) return false;
      let options;
      if (bestLine) {
        const li = this.lines.indexOf(bestLine);
        let pls;
        if (plcVer[li] === lineVer[li]) pls = plcCache[li];
        else { pls = this.placements(bestLine, grid, 12); plcVer[li] = lineVer[li]; plcCache[li] = pls; }
        if (pls && pls.length) {
          const score = pl => { let s = 0; for (let i = 0; i < bestLine.L; i++) { const b = this.baseBelief[bestLine.cells[i]]; s += pl[i] === F ? Math.log(Math.max(b, 1e-9)) : Math.log(Math.max(1 - b, 1e-9)); } return s; };
          pls.sort((a, b) => score(b) - score(a));
          options = pls.map(pl => {
            const opts = [];
            for (let i = 0; i < bestLine.L; i++) { const c = bestLine.cells[i]; if (grid[c] === U) opts.push([c, pl[i]]); }
            return opts;
          });
        }
      }
      if (!options) {
        let cell = -1, bestAct = -1;
        for (let c = 0; c < this.N; c++) {
          if (grid[c] !== U) continue;
          const a = this.dfsAct[c] * (1 + Math.abs(this.baseBelief[c] - 0.5));
          if (a > bestAct) { bestAct = a; cell = c; }
        }
        const v0 = this.dfsPhase[cell];
        options = [[[cell, v0]], [[cell, v0 === F ? E : F]]];
      }
      const mark = trail.length;
      stack.push({ mark, options, next: 0 });
      const dirty = new Uint8Array(NL);
      for (const [c, v] of options[0]) {
        if (grid[c] === U) assign(c, v);
        dirty[(c / this.p.W) | 0] = 1; dirty[this.p.H + (c % this.p.W)] = 1;
      }
      st = propTrail(dirty);
      if (st === 'out') return false;
    }
  }
  rebuildSnaps() {
    if (this.snapsValid) return;
    const g = this.baseGrid.slice();
    for (const e of this.stack) { e.snap = g.slice(); g[e.cell] = e.val; }
    this.snapsValid = true;
  }
  backtrack() {
    this.rebuildSnaps();
    let pops = 0;
    while (this.stack.length) {
      if (++pops > 60) return false;
      const top = this.stack[this.stack.length - 1];
      this.stack.length--;
      if (top.flipped) continue;
      this.grid.set(top.snap);
      const v = top.val === F ? E : F;
      this.stack.push({ snap: top.snap, cell: top.cell, val: v, flipped: true, conf: top.conf, origVal: top.origVal !== undefined ? top.origVal : top.val });
      this.flips++;
      this.grid[top.cell] = v;
      const dirty = new Uint8Array(this.lines.length);
      dirty[(top.cell / this.p.W) | 0] = 1; dirty[this.p.H + (top.cell % this.p.W)] = 1;
      const st = this.propagate(this.grid, dirty);
      if (st === 'solved') { this.solvedFlag = true; return true; }
      if (st === 'out') return true;
      if (st === 'stuck') { this.pendingDirty = dirty; return true; }
    }
    return false;
  }
  restart() {
    this.attempt++;
    if (this.attempt > 24) { this.dead = true; return; }
    this.stack = [];
    this.flips = 0; this.coreIters = 0; this.coreOuts = 0; this.deepTried = false;
    this.grid.set(this.baseGrid);
    this.pendingDirty = null;
    this.coreCdcl = null; this.coreSnap = null;
    this.decCdcl = null; this.coreClauses = []; this.lastCoreKey = null;
    this.flipState = new Map();
    this.bpFull(this.baseGrid);
    this.baseBelief = this.belief.slice();
    this.baseMR = this.mR.slice();
    this.baseMC = this.mC.slice();
    this.beliefsFresh = true;
  }
  flipByActivity() {
    let best = null, bestAct = -1;
    for (const e of this.stack) {
      const a = this.dfsAct ? this.dfsAct[e.cell] : 0;
      if (a > bestAct) { bestAct = a; best = e; }
    }
    if (!best) return false;
    best.flipped = !best.flipped;
    best.val = best.val === F ? E : F;
    this.flipState.set(best.cell, best.flipped);
    if (this.dfsAct) this.dfsAct[best.cell] = 0;
    this.flips++;
    this.snapsValid = false;
    this.grid.set(this.baseGrid);
    for (const e of this.stack) this.grid[e.cell] = e.val;
    const st = this.propagate(this.grid, null);
    if (st === 'solved') { this.solvedFlag = true; return true; }
    if (st === 'out') return false;
    this.coreDirect = true;
    return true;
  }
  stateProbs(line, grid) {
    const { cells, L, S, tE, tF, accept, sLo, sHi } = line, NEG = -1e100;
    const lf = new Float64Array((L + 1) * S).fill(NEG), lb = new Float64Array((L + 1) * S).fill(NEG);
    const lwF = new Float64Array(L), lwE = new Float64Array(L);
    for (let i = 0; i < L; i++) {
      const g = grid[cells[i]];
      if (g === F) { lwF[i] = 0; lwE[i] = NEG; }
      else if (g === E) { lwF[i] = NEG; lwE[i] = 0; }
      else { const p = this.pin[i]; lwF[i] = Math.log(Math.max(p, 1e-12)); lwE[i] = Math.log(Math.max(1 - p, 1e-12)); }
    }
    const lse2 = (a, b) => a === NEG ? b : b === NEG ? a : a > b ? a + Math.log1p(Math.exp(b - a)) : b + Math.log1p(Math.exp(a - b));
    lf[0] = 0;
    for (let i = 0; i < L; i++) {
      const base = i * S, nb = (i + 1) * S;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const v = lf[base + s]; if (v === NEG) continue;
        const se = tE[s], sf = tF[s];
        if (se >= 0 && lwE[i] !== NEG) lf[nb + se] = lse2(lf[nb + se], v + lwE[i]);
        if (sf >= 0 && lwF[i] !== NEG) lf[nb + sf] = lse2(lf[nb + sf], v + lwF[i]);
      }
    }
    let logZ = NEG;
    for (let s = sLo[L]; s <= sHi[L]; s++) if (accept[s]) logZ = lse2(logZ, lf[L * S + s]);
    for (let s = 0; s < S; s++) if (accept[s]) lb[L * S + s] = 0;
    for (let i = L - 1; i >= 0; i--) {
      const base = i * S, nb = (i + 1) * S;
      for (let s = sLo[i]; s <= sHi[i]; s++) {
        const se = tE[s], sf = tF[s]; let v = NEG;
        if (se >= 0 && lwE[i] !== NEG && lb[nb + se] !== NEG) v = lse2(v, lwE[i] + lb[nb + se]);
        if (sf >= 0 && lwF[i] !== NEG && lb[nb + sf] !== NEG) v = lse2(v, lwF[i] + lb[nb + sf]);
        lb[base + s] = v;
      }
    }
    this.work += L * S * 2;
    const out = new Float64Array((L + 1) * S);
    if (logZ === NEG) return out;
    for (let i = 0; i <= L; i++) for (let s = sLo[i]; s <= sHi[i]; s++) {
      const a = lf[i * S + s], b = lb[i * S + s];
      if (a !== NEG && b !== NEG) out[i * S + s] = Math.exp(a + b - logZ);
    }
    return out;
  }
  buildCNFauto(grid) {
    const { W, H } = this.p;
    let litBuf = new Int32Array(1 << 16), litUsed = 0, lenBuf = new Int32Array(1 << 12), lenUsed = 0;
    let nVars = W * H;
    const phase = [0], act = [0];
    const addClause = lits => {
      if (!lits.length) return;
      if (lenUsed === lenBuf.length) { const nb = new Int32Array(lenBuf.length * 2); nb.set(lenBuf); lenBuf = nb; }
      if (litUsed + lits.length > litBuf.length) { const nb = new Int32Array(Math.max(litBuf.length * 2, litUsed + lits.length)); nb.set(litBuf); litBuf = nb; }
      lenBuf[lenUsed++] = lits.length;
      for (const l of lits) litBuf[litUsed++] = l;
    };
    for (let c = 0; c < W * H; c++) {
      phase.push(this.belief[c] >= 0.5 ? 1 : -1);
      act.push(1 + 5000 * Math.pow(Math.abs(this.belief[c] - 0.5), 6));
      if (grid[c] === F) addClause([c + 1]);
      else if (grid[c] === E) addClause([-(c + 1)]);
    }
    for (let li = 0; li < this.lines.length; li++) {
      const line = this.lines[li], { cells, L, S, tE, tF, accept, sLo, sHi } = line;
      let hasUnk = false;
      for (const c of cells) if (grid[c] === U) { hasUnk = true; break; }
      if (!hasUnk) continue;
      const aVar = [];
      for (let i = 0; i <= L; i++) {
        const row = new Int32Array(S).fill(-1);
        for (let s = sLo[i]; s <= sHi[i]; s++) { const v = ++nVars; row[s] = v; phase[v] = -1; act[v] = 0.3; }
        aVar.push(row);
      }
      const mIn = li < H ? this.mC : this.mR;
      for (let i = 0; i < L; i++) this.pin[i] = mIn[cells[i]];
      const stateP = this.stateProbs(line, grid);
      for (let i = 0; i <= L; i++) for (let s = sLo[i]; s <= sHi[i]; s++) if (stateP[i * S + s] >= 0.5) phase[aVar[i][s]] = 1;
      addClause([aVar[0][0]]);
      for (let i = 0; i <= L; i++) {
        const vars = [];
        for (let s = sLo[i]; s <= sHi[i]; s++) vars.push(aVar[i][s]);
        addClause(vars);
        if (vars.length > 1) {
          const aux = [];
          for (let a = 0; a < vars.length - 1; a++) { const v = ++nVars; aux.push(v); phase[v] = -1; act[v] = 0.3; }
          addClause([-vars[0], aux[0]]);
          addClause([-vars[vars.length - 1], -aux[aux.length - 1]]);
          for (let a = 1; a < vars.length - 1; a++) {
            addClause([-vars[a], aux[a]]);
            addClause([-aux[a - 1], aux[a]]);
            addClause([-vars[a], -aux[a - 1]]);
          }
        }
      }
      for (let i = 0; i < L; i++) {
        const x = cells[i] + 1, preds = new Map();
        for (let s = sLo[i]; s <= sHi[i]; s++) {
          const se = tE[s], sf = tF[s];
          const sfOk = sf >= 0 && sf >= sLo[i + 1] && sf <= sHi[i + 1];
          const seOk = se >= 0 && se >= sLo[i + 1] && se <= sHi[i + 1];
          if (sfOk) addClause([-aVar[i][s], -x, aVar[i + 1][sf]]); else addClause([-aVar[i][s], -x]);
          if (seOk) addClause([-aVar[i][s], x, aVar[i + 1][se]]); else addClause([-aVar[i][s], x]);
          if (seOk) { if (!preds.has(se)) preds.set(se, []); preds.get(se).push(aVar[i][s]); }
          if (sfOk) { if (!preds.has(sf)) preds.set(sf, []); preds.get(sf).push(aVar[i][s]); }
        }
        for (let t = sLo[i + 1]; t <= sHi[i + 1]; t++) addClause([-aVar[i + 1][t], ...(preds.get(t) || [])]);
      }
      const accVars = [];
      for (let s = sLo[L]; s <= sHi[L]; s++) if (accept[s]) accVars.push(aVar[L][s]);
      addClause(accVars);
    }
    this.work += lenUsed * 2 + (litUsed >> 1);
    return { nVars, allLits: litBuf.slice(0, litUsed), lens: lenBuf.slice(0, lenUsed), phase: Int8Array.from(phase), act: Float64Array.from(act) };
  }
  cdclCoreFinish() {
    if (!this.coreCdcl || !this.coreSnap || this.coreSnap.some((v, i) => v !== this.grid[i])) {
      const { nVars, allLits, lens, phase, act } = this.buildCNFauto(this.grid);
      if (!this.coreCdcl) this.coreCdcl = new CDCL(nVars, allLits, lens, phase, act, this.N);
      else this.coreCdcl.reset(nVars, allLits, lens, phase, act);
      this.coreSnap = this.grid.slice();
    }
    const ucd = this.coreCdcl, bp0 = ucd.props, bc0 = ucd.conflicts;
    let confCap = 30000, propCap = 4_000_000;
    if (this.coreOuts >= 2) { confCap = 240000; propCap = 32_000_000; }
    if (!this.deepTried && this.coreIters > 150) {
      this.deepTried = true;
      confCap = 2_000_000;
      propCap = Math.max(4_000_000, Math.floor((this.cap - this.work) / 12));
    }
    const res = ucd.solve(bc0 + confCap, bp0 + propCap);
    if (res === null) this.coreOuts = (this.coreOuts || 0) + 1; else this.coreOuts = 0;
    this.work += (ucd.props - bp0) * 10 + (ucd.conflicts - bc0) * 200;
    if (res === true) {
      for (let c = 0; c < this.N; c++) this.grid[c] = ucd.assign[c + 1] === 1 ? F : E;
      if (this.verify(this.grid)) { this.solvedFlag = true; return 'solved'; }
      return 'out';
    }
    if (res === null) return 'out';
    ucd.assumpSet = new Set(this.stack.map(e => e.cell + 1));
    let coreLits = ucd.lastConfl !== undefined ? ucd.analyzeFinal(ucd.lastConfl) : [];
    if (!this.decCdcl) {
      const phase = new Int8Array(this.N + 1).fill(-1), act = new Float64Array(this.N + 1).fill(1);
      for (const e of this.stack) act[e.cell + 1] = 1 + (1 - (e.conf !== undefined ? e.conf : 0.5)) * 1000;
      this.decCdcl = new CDCL(this.N, [], [], phase, act, this.N);
    }
    const dec = this.decCdcl;
    for (const e of this.stack) {
      const v = e.cell + 1;
      const a = 1 + (1 - (e.conf !== undefined ? e.conf : 0.5)) * 1000 + Math.min(this.dfsAct ? this.dfsAct[e.cell] : 0, 5000) * 0.1;
      if (dec.activity[v] < a) { dec.activity[v] = a; dec.heapPush(v); }
    }
    const coreClause = [], seenC = new Set(), flipState = new Map();
    for (const e of this.stack) flipState.set(e.cell, e.flipped);
    for (const l of coreLits) {
      const c = Math.abs(l) - 1;
      if (seenC.has(c)) continue;
      seenC.add(c);
      coreClause.push(flipState.get(c) ? -(c + 1) : c + 1);
    }
    if (!coreClause.length) { if (!this.stack.length) this.dead = true; return 'exhausted'; }
    const coreKey = coreClause.slice().sort((a, b) => a - b).join(',');
    if (coreKey === this.lastCoreKey) return 'exhausted';
    this.lastCoreKey = coreKey;
    this.coreClauses.push(coreClause);
    dec.cancelUntil(0);
    const dci = dec.addLearnt(coreClause, 0);
    if (coreClause.length === 1) dec.enqueue(coreClause[0], dci);
    for (const l of coreClause) dec.bump(Math.abs(l));
    const dp0 = dec.props, dc0 = dec.conflicts;
    const dres = dec.solve(dc0 + 20000, dp0 + 2_000_000);
    this.work += (dec.props - dp0) * 10 + (dec.conflicts - dc0) * 200;
    if (dres !== true) return 'exhausted';
    const flipSet = new Set();
    for (const e of this.stack) if (dec.assign[e.cell + 1] === 1) flipSet.add(e.cell);
    {
      const confOf = new Map(this.stack.map(e => [e.cell, e.conf !== undefined ? e.conf : 0.5]));
      const satisfied = fs => {
        for (const clause of this.coreClauses) {
          let ok = false;
          for (const l of clause) { const c = Math.abs(l) - 1; if ((l > 0) === fs.has(c)) { ok = true; break; } }
          if (!ok) return false;
        }
        return true;
      };
      const ordered = [...flipSet].sort((a, b) => (confOf.get(b) || 0) - (confOf.get(a) || 0));
      for (const c of ordered) { flipSet.delete(c); if (!satisfied(flipSet)) flipSet.add(c); }
    }
    const confOf2 = new Map(this.stack.map(e => [e.cell, e.conf !== undefined ? e.conf : 0.5]));
    const delta = [];
    for (const e of this.stack) {
      const orig = e.origVal !== undefined ? e.origVal : e.val;
      e.origVal = orig;
      if (flipSet.has(e.cell) !== e.flipped) delta.push(e);
    }
    delta.sort((a, b) => (confOf2.get(a.cell) || 0) - (confOf2.get(b.cell) || 0));
    const rebuild = () => {
      this.grid.set(this.baseGrid);
      for (const x of this.stack) this.grid[x.cell] = x.val;
      return this.propagate(this.grid, null);
    };
    for (const e of delta) {
      e.flipped = !e.flipped;
      e.val = e.val === F ? E : F;
      this.flipState.set(e.cell, e.flipped);
    }
    let st = rebuild();
    if (st === 'solved') { this.solvedFlag = true; return 'solved'; }
    if (st === 'out') return 'out';
    if (st === 'contradiction') {
      const revOrder = delta.slice().sort((a, b) => (confOf2.get(b.cell) || 0) - (confOf2.get(a.cell) || 0));
      for (const e of revOrder) {
        e.flipped = !e.flipped;
        e.val = e.val === F ? E : F;
        this.flipState.set(e.cell, e.flipped);
        const lockLit = e.flipped ? e.cell + 1 : -(e.cell + 1);
        dec.cancelUntil(0);
        const lci = dec.addLearnt([lockLit], 0);
        dec.enqueue(lockLit, lci);
        st = rebuild();
        if (st === 'solved') { this.solvedFlag = true; return 'solved'; }
        if (st === 'out') return 'out';
        if (st !== 'contradiction') break;
      }
    }
    this.snapsValid = false;
    this.coreIters++;
    this.coreDirect = true;
    return 'flipped';
  }
  decimate(sliceEnd) {
    for (;;) {
      if (this.dead) return false;
      if (this.work > sliceEnd) return false;
      if (this.solvedFlag) return true;
      let seed = null;
      if (this.pendingDirty) {
        seed = [];
        for (let l = 0; l < this.lines.length; l++) if (this.pendingDirty[l]) seed.push(l);
        this.pendingDirty = null;
      }
      if (this.flips > 80 || this.coreIters > 2000) { this.restart(); if (this.solvedFlag) return true; if (this.dead) return false; continue; }
      if (this.coreDirect) {
        this.coreDirect = false;
        let unkN = 0;
        for (let i = 0; i < this.N; i++) if (this.grid[i] === U) unkN++;
        if (unkN <= 1000 && unkN > 0) {
          const fr = this.cdclCoreFinish();
          if (fr === 'solved') return true;
          if (fr === 'flipped') continue;
          if (fr === 'out') {
            this.dfsExhausted = false;
            if (this.vsidsDfs(sliceEnd)) return true;
            if (!this.dfsExhausted) return false;
            if (this.flipByActivity()) continue;
          }
        }
      }
      if (this.beliefsFresh) this.beliefsFresh = false;
      else if (!this.bp(this.grid, seed, this.lines.length * (this.stack.length === 0 ? 30 : 6))) {
        if (this.work > sliceEnd) return false;
        if (!this.backtrack()) { this.restart(); if (this.dead) return false; }
        continue;
      }
      {
        let suspectIdx = -1;
        for (let si = 0; si < this.stack.length; si++) {
          const e = this.stack[si];
          if (this.grid[e.cell] !== e.val) continue;
          const b = this.belief[e.cell];
          if ((e.val === F && b < 0.005) || (e.val === E && b > 0.995)) { suspectIdx = si; break; }
        }
        if (suspectIdx >= 0) {
          this.rebuildSnaps();
          const snap = this.stack[suspectIdx].snap;
          this.stack.length = suspectIdx;
          this.grid.set(snap);
          this.flips++;
          const st = this.propagate(this.grid, null);
          if (st === 'solved') { this.solvedFlag = true; return true; }
          if (st === 'out') return false;
          if (st === 'contradiction') { if (!this.backtrack()) { this.restart(); if (this.dead) return false; } }
          continue;
        }
      }
      const unk = [];
      for (let i = 0; i < this.N; i++) if (this.grid[i] === U) unk.push(i);
      if (!unk.length) { this.solvedFlag = this.verify(this.grid); if (!this.solvedFlag) this.dead = true; return this.solvedFlag; }
      if (unk.length <= 1000) {
        const fr = this.cdclCoreFinish();
        if (fr === 'solved') return true;
        if (fr === 'flipped') continue;
        if (fr === 'out') {
          this.dfsExhausted = false;
          if (this.vsidsDfs(sliceEnd)) return true;
          if (!this.dfsExhausted) return false;
          if (this.flipByActivity()) continue;
        }
        if (!this.backtrack()) { this.restart(); if (this.solvedFlag) return true; if (this.dead) return false; }
        continue;
      }
      const att = this.attempt;
      const jitter = i => (((i * 2654435761 + att * 40503) >>> 0) % 1000) / 1000;
      unk.sort((a, b) => (Math.abs(this.belief[b] - 0.5) * (1 + 0.1 * jitter(b)) - Math.abs(this.belief[a] - 0.5) * (1 + 0.1 * jitter(a))) || (a - b));
      let batch = [];
      if (this.stack.length === 0 && this.agree) {
        for (const i of unk) { const a = this.agree[i]; if (a >= 0.9999 || a <= 0.0001) batch.push([i, a >= 0.5 ? F : E]); }
      } else {
        for (const i of unk) { const b = this.belief[i]; if (b >= 0.9995 || b <= 0.0005) batch.push([i, b >= 0.5 ? F : E]); }
      }
      if (batch.length < 12 && unk.length > 12) {
        const inB = new Set(batch.map(([c]) => c));
        for (const i of unk) {
          if (batch.length >= 12) break;
          if (!inB.has(i)) batch.push([i, this.belief[i] >= 0.5 ? F : E]);
        }
      }
      if (!batch.length) batch = [[unk[0], this.belief[unk[0]] >= 0.5 ? F : E]];
      if (unk.length <= 900 && batch.length > 40) batch.length = 40;
      const dirty = new Uint8Array(this.lines.length);
      for (const [c, v] of batch) {
        const wasFlipped = this.flipState.get(c);
        const applied = wasFlipped ? (v === F ? E : F) : v;
        this.stack.push({ snap: this.grid.slice(), cell: c, val: applied, flipped: !!wasFlipped, conf: Math.abs(this.belief[c] - 0.5), origVal: v });
        this.grid[c] = applied;
        dirty[(c / this.p.W) | 0] = 1; dirty[this.p.H + (c % this.p.W)] = 1;
      }
      const st = this.propagate(this.grid, dirty);
      if (st === 'solved') { this.solvedFlag = true; return true; }
      if (st === 'out') return false;
      if (st === 'contradiction') {
        const r = this.cdclCoreFinish();
        if (r === 'solved') return true;
        if (r === 'flipped') continue;
        if (!this.backtrack()) { this.restart(); if (this.dead) return false; }
        continue;
      }
      this.pendingDirty = dirty;
    }
  }
  solve(cap) {
    this.cap = cap;
    if (this.solvedFlag) return true;
    if (this.dead) return false;
    if (!this.started) {
      this.started = true;
      const st = this.propagate(this.grid, null);
      if (st === 'solved') { this.solvedFlag = true; return true; }
      if (st === 'contradiction') { this.dead = true; return false; }
      if (st === 'out') return false;
      this.baseGrid = this.grid.slice();
      this.bpFull(this.baseGrid);
      this.baseBelief = this.belief.slice();
      this.baseMR = this.mR.slice();
      this.baseMC = this.mC.slice();
      this.beliefsFresh = true;
      if (this.work > this.cap) return false;
    }
    return this.decimate(cap);
  }
}
class CDCL {
  constructor(nVars, allLits, lens, phaseInit, actInit, nCells) {
    this.nCells = nCells;
    this.reset(nVars, allLits, lens, phaseInit, actInit);
  }
  reset(nVars, allLits, lens, phaseInit, actInit) {
    this.n = nVars;
    const grow = (arr, Ctor, n) => arr && arr.length >= n ? arr : new Ctor(Math.max(n, arr ? arr.length * 2 : 16));
    this.pool = grow(this.pool, Int32Array, allLits.length);
    this.pool.set(allLits); this.poolUsed = allLits.length;
    this.cstart = grow(this.cstart, Int32Array, lens.length);
    this.clen = grow(this.clen, Int32Array, lens.length);
    let off = 0;
    for (let i = 0; i < lens.length; i++) { this.cstart[i] = off; this.clen[i] = lens[i]; off += lens[i]; }
    this.nClauses = lens.length;
    if (!this.learnt) { this.learnt = []; this.lbd = []; }
    this.learnt.length = lens.length; this.learnt.fill(0);
    this.lbd.length = lens.length; this.lbd.fill(0);
    this.assign = grow(this.assign, Int8Array, nVars + 1); this.assign.fill(0);
    this.level = grow(this.level, Int32Array, nVars + 1); this.level.fill(0);
    this.reason = grow(this.reason, Int32Array, nVars + 1); this.reason.fill(-1);
    if (!this.trail) { this.trail = []; this.trailLim = []; }
    this.trail.length = 0; this.trailLim.length = 0; this.qhead = 0;
    this.activity = grow(this.activity, Float64Array, nVars + 1);
    for (let v = 1; v <= nVars; v++) this.activity[v] = actInit[v];
    this.phase = grow(this.phase, Int8Array, nVars + 1);
    for (let v = 1; v <= nVars; v++) this.phase[v] = phaseInit[v];
    this.varInc = 1;
    this.seen = new Uint8Array(nVars + 1);
    this.lastConfl = undefined;
    if (!this.watchers || this.watchers.length < 2 * (nVars + 1)) { this.watchers = new Array(2 * (nVars + 1)); this.binImp = new Array(2 * (nVars + 1)); }
    for (let i = 0; i < 2 * (nVars + 1); i++) { if (this.watchers[i]) this.watchers[i].length = 0; if (this.binImp[i]) this.binImp[i].length = 0; }
    for (let ci = 0; ci < this.nClauses; ci++) this.attach(ci);
    if (!this.heapC) { this.heapC = []; this.heapA = []; }
    this.heapC.length = 0; this.heapA.length = 0;
    this.posC = grow(this.posC, Int32Array, nVars + 1); this.posC.fill(-1);
    this.posA = grow(this.posA, Int32Array, nVars + 1); this.posA.fill(-1);
    for (let v = 1; v <= nVars; v++) this.heapPush(v);
    this.conflicts = 0; this.props = 0; this.ok = true;
    for (let ci = 0; ci < this.nClauses; ci++) if (this.clen[ci] === 1) { if (!this.enqueue(this.pool[this.cstart[ci]], ci)) this.ok = false; }
    if (this.ok) { const c0 = this.propagate(); if (c0 !== -1) { this.ok = false; this.lastConfl = c0; } }
  }
  widx(lit) { return lit > 0 ? lit * 2 : -lit * 2 + 1; }
  attach(ci) {
    const st = this.cstart[ci], len = this.clen[ci];
    if (len === 1) return;
    const c0 = this.pool[st], c1 = this.pool[st + 1];
    if (len === 2) { (this.binImp[this.widx(-c0)] ||= []).push(c1, ci); (this.binImp[this.widx(-c1)] ||= []).push(c0, ci); return; }
    (this.watchers[this.widx(c0)] ||= []).push(ci, c1);
    (this.watchers[this.widx(c1)] ||= []).push(ci, c0);
  }
  addLearnt(lits, lbd) {
    if (this.poolUsed > 10_000_000) this.reduceDB();
    const ci = this.nClauses++;
    if (ci >= this.cstart.length) {
      const ns = new Int32Array(Math.max(16, this.cstart.length * 2)); ns.set(this.cstart); this.cstart = ns;
      const nl = new Int32Array(Math.max(16, this.clen.length * 2)); nl.set(this.clen); this.clen = nl;
    }
    const need = this.poolUsed + lits.length;
    if (need > this.pool.length) { const np = new Int32Array(Math.max(this.pool.length * 2, need)); np.set(this.pool); this.pool = np; }
    this.cstart[ci] = this.poolUsed; this.clen[ci] = lits.length;
    for (let t = 0; t < lits.length; t++) this.pool[this.poolUsed + t] = lits[t];
    this.poolUsed = need;
    this.learnt.push(1); this.lbd.push(lbd);
    if (lits.length > 1) this.attach(ci);
    return ci;
  }
  enqueue(lit, reason) {
    const v = lit > 0 ? lit : -lit, val = lit > 0 ? 1 : -1;
    if (this.assign[v] !== 0) return this.assign[v] === val;
    this.assign[v] = val; this.phase[v] = val; this.level[v] = this.trailLim.length; this.reason[v] = reason;
    this.trail.push(lit);
    return true;
  }
  propagate() {
    const assign = this.assign, pool = this.pool;
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      this.props++;
      const bins = this.binImp[this.widx(p)];
      if (bins) for (let bi = 0; bi < bins.length; bi += 2) {
        const q = bins[bi], ci = bins[bi + 1], qv = assign[q > 0 ? q : -q];
        if (qv === 0) { if (!this.enqueue(q, ci)) { this.qhead = this.trail.length; return ci; } }
        else if ((q > 0) !== (qv === 1)) { this.qhead = this.trail.length; return ci; }
      }
      const ws = this.watchers[this.widx(-p)];
      if (!ws) continue;
      let i = 0, j = 0;
      while (i < ws.length) {
        const ci = ws[i], blocker = ws[i + 1], bv = assign[blocker > 0 ? blocker : -blocker];
        if (bv !== 0 && (blocker > 0) === (bv === 1)) { ws[j] = ci; ws[j + 1] = blocker; j += 2; i += 2; continue; }
        const st = this.cstart[ci], len = this.clen[ci];
        if (pool[st] === -p) { pool[st] = pool[st + 1]; pool[st + 1] = -p; }
        const c0 = pool[st], c0v = assign[c0 > 0 ? c0 : -c0];
        if (c0v !== 0 && (c0 > 0) === (c0v === 1)) { ws[j] = ci; ws[j + 1] = c0; j += 2; i += 2; continue; }
        let found = false;
        for (let t = 2; t < len; t++) {
          const lt = pool[st + t], lv = assign[lt > 0 ? lt : -lt];
          if (lv === 0 || (lt > 0) === (lv === 1)) { pool[st + 1] = lt; pool[st + t] = -p; (this.watchers[this.widx(lt)] ||= []).push(ci, c0); found = true; break; }
        }
        if (found) { i += 2; continue; }
        ws[j] = ci; ws[j + 1] = c0; j += 2; i += 2;
        if (c0v !== 0) {
          while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; j += 2; i += 2; }
          ws.length = j; this.qhead = this.trail.length; return ci;
        }
        if (!this.enqueue(c0, ci)) {
          while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; j += 2; i += 2; }
          ws.length = j; this.qhead = this.trail.length; return ci;
        }
      }
      ws.length = j;
    }
    return -1;
  }
  heapOf(v) { return v <= this.nCells ? [this.heapC, this.posC] : [this.heapA, this.posA]; }
  heapPush(v) {
    const [heap, pos] = this.heapOf(v);
    if (pos[v] !== -1) { this.heapUp(heap, pos, pos[v]); return; }
    pos[v] = heap.length; heap.push(v); this.heapUp(heap, pos, heap.length - 1);
  }
  heapUp(heap, pos, i) {
    const v = heap[i], act = this.activity;
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (act[heap[par]] >= act[v]) break;
      heap[i] = heap[par]; pos[heap[i]] = i; i = par;
    }
    heap[i] = v; pos[v] = i;
  }
  heapDown(heap, pos, i) {
    const v = heap[i], act = this.activity;
    for (;;) {
      const l = i * 2 + 1, r = l + 1;
      let m = i;
      if (l < heap.length && act[heap[l]] > act[v]) m = l;
      if (r < heap.length && act[heap[r]] > act[heap[m]]) m = r;
      if (m === i) break;
      heap[i] = heap[m]; pos[heap[i]] = i; i = m;
    }
    heap[i] = v; pos[v] = i;
  }
  heapPop(heap, pos) {
    const top = heap[0], last = heap.pop();
    pos[top] = -1;
    if (heap.length) { heap[0] = last; pos[last] = 0; this.heapDown(heap, pos, 0); }
    return top;
  }
  bump(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) { for (let i = 1; i <= this.n; i++) this.activity[i] *= 1e-100; this.varInc *= 1e-100; }
    const [heap, pos] = this.heapOf(v);
    if (pos[v] !== -1) this.heapUp(heap, pos, pos[v]);
  }
  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const lit = this.trail[i], v = lit > 0 ? lit : -lit;
      this.assign[v] = 0; this.reason[v] = -1; this.heapPush(v);
    }
    this.trail.length = target; this.trailLim.length = level;
    if (this.qhead > target) this.qhead = target;
  }
  analyze(confl) {
    const learnt = [0], seen = this.seen || (this.seen = new Uint8Array(this.n + 1));
    let pathC = 0, p = 0, idx = this.trail.length - 1, ci = confl;
    const curLevel = this.trailLim.length;
    do {
      const st = this.cstart[ci], len = this.clen[ci];
      for (let t = 0; t < len; t++) {
        const lit = this.pool[st + t];
        if (lit === p) continue;
        const v = lit > 0 ? lit : -lit;
        if (!seen[v] && this.level[v] > 0) {
          this.bump(v); seen[v] = 1;
          if (this.level[v] >= curLevel) pathC++; else learnt.push(lit);
        }
      }
      while (!seen[Math.abs(this.trail[idx--])]) {}
      p = this.trail[idx + 1]; seen[Math.abs(p)] = 0; pathC--;
      ci = this.reason[Math.abs(p)];
    } while (pathC > 0);
    learnt[0] = -p;
    if (learnt.length > 2) {
      const absLevels = new Set();
      for (const l of learnt) absLevels.add(this.level[Math.abs(l)]);
      const seen2 = this.seen2 || (this.seen2 = new Uint8Array(this.n + 1));
      const redundant = lit0 => {
        const stack = [lit0], marked = [];
        let ok = true;
        while (stack.length && ok) {
          const lit = stack.pop(), rci = this.reason[Math.abs(lit)];
          if (rci < 0) { ok = false; break; }
          const rst = this.cstart[rci], rlen = this.clen[rci];
          for (let t = 0; t < rlen; t++) {
            const l2 = this.pool[rst + t];
            if (l2 === -lit) continue;
            const v2 = Math.abs(l2);
            if (seen2[v2] || this.level[v2] === 0) continue;
            if (seen[v2]) { seen2[v2] = 1; marked.push(v2); }
            else if (this.reason[v2] >= 0 && absLevels.has(this.level[v2])) { seen2[v2] = 1; marked.push(v2); stack.push(l2); }
            else { ok = false; break; }
          }
        }
        for (const v of marked) seen2[v] = 0;
        return ok;
      };
      const orig = learnt.slice(), kept = [learnt[0]];
      for (let i = 1; i < learnt.length; i++) if (!redundant(learnt[i])) kept.push(learnt[i]);
      learnt.length = 0;
      for (const l of kept) learnt.push(l);
      for (let i = 1; i < orig.length; i++) seen[Math.abs(orig[i])] = 0;
    } else {
      for (let i = 1; i < learnt.length; i++) seen[Math.abs(learnt[i])] = 0;
    }
    let bt = 0;
    if (learnt.length > 1) {
      let maxI = 1;
      for (let i = 2; i < learnt.length; i++) if (this.level[Math.abs(learnt[i])] > this.level[Math.abs(learnt[maxI])]) maxI = i;
      const tmp = learnt[1]; learnt[1] = learnt[maxI]; learnt[maxI] = tmp;
      bt = this.level[Math.abs(learnt[1])];
    }
    this.varInc /= 0.95;
    const lvlSet = new Set();
    for (const l of learnt) lvlSet.add(this.level[Math.abs(l)]);
    return { learnt, bt, lbd: lvlSet.size };
  }
  analyzeFinal(confl) {
    const core = [], seen = this.seen || (this.seen = new Uint8Array(this.n + 1));
    const st = this.cstart[confl], len = this.clen[confl], marked = [];
    for (let t = 0; t < len; t++) { const v = Math.abs(this.pool[st + t]); if (!seen[v]) { seen[v] = 1; marked.push(v); } }
    for (let i = this.trail.length - 1; i >= 0; i--) {
      const lit = this.trail[i], v = Math.abs(lit);
      if (!seen[v]) continue;
      const rci = this.reason[v];
      if (rci < 0) { if (this.assumpSet && this.assumpSet.has(v)) core.push(lit); }
      else if (this.clen[rci] === 1) { if (this.assumpSet && this.assumpSet.has(v)) core.push(lit); }
      else {
        const rst = this.cstart[rci], rlen = this.clen[rci];
        for (let t = 0; t < rlen; t++) {
          const l2 = this.pool[rst + t];
          if (l2 === lit) continue;
          const v2 = Math.abs(l2);
          if (!seen[v2]) { seen[v2] = 1; marked.push(v2); }
        }
      }
    }
    for (const v of marked) seen[v] = 0;
    return core;
  }
  luby(i) {
    let k = 1;
    while ((1 << k) - 1 < i) k++;
    if (i === (1 << k) - 1) return 1 << (k - 1);
    return this.luby(i - (1 << (k - 1)) + 1);
  }
  reduceDB() {
    const locked = new Set();
    for (let v = 1; v <= this.n; v++) if (this.assign[v] !== 0 && this.reason[v] >= 0) locked.add(this.reason[v]);
    const cand = [], lbdThr = this.nClauses > 15000 ? 2 : 4;
    for (let i = 0; i < this.nClauses; i++) if (this.learnt[i] && this.clen[i] >= 2 && this.lbd[i] > lbdThr && !locked.has(i)) cand.push(i);
    cand.sort((a, b) => this.clen[b] - this.clen[a]);
    const remove = new Set(cand.slice(0, Math.floor(cand.length / 2)));
    if (!remove.size) return;
    const remap = new Int32Array(this.nClauses).fill(-1);
    const newPool = new Int32Array(this.poolUsed), newStart = new Int32Array(this.nClauses), newLen = new Int32Array(this.nClauses);
    const newLearnt = new Array(this.nClauses), newLbd = new Array(this.nClauses);
    let np = 0, nc = 0;
    for (let i = 0; i < this.nClauses; i++) {
      if (remove.has(i)) continue;
      remap[i] = nc;
      newStart[nc] = np; newLen[nc] = this.clen[i];
      for (let t = 0; t < this.clen[i]; t++) newPool[np++] = this.pool[this.cstart[i] + t];
      newLearnt[nc] = this.learnt[i]; newLbd[nc] = this.lbd[i]; nc++;
    }
    this.pool = newPool; this.poolUsed = np;
    this.cstart = newStart; this.clen = newLen;
    this.nClauses = nc; newLearnt.length = nc; newLbd.length = nc; this.learnt = newLearnt; this.lbd = newLbd;
    for (let v = 1; v <= this.n; v++) if (this.reason[v] >= 0) this.reason[v] = remap[this.reason[v]];
    for (let i = 0; i < this.watchers.length; i++) if (this.watchers[i]) this.watchers[i].length = 0;
    for (let i = 0; i < this.binImp.length; i++) if (this.binImp[i]) this.binImp[i].length = 0;
    for (let ci = 0; ci < this.nClauses; ci++) this.attach(ci);
  }
  solve(maxConflicts, maxProps = Infinity) {
    if (!this.ok) return false;
    let restart = 1, budget = this.luby(restart) * 100, since = 0, reduceAt = 1500;
    const lbdQ = new Float64Array(50);
    let lbdQHead = 0, lbdQCount = 0, lbdQSum = 0, lbdSumAll = 0;
    for (;;) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        if (this.trailLim.length === 0) { this.lastConfl = confl; return false; }
        const { learnt, bt, lbd } = this.analyze(confl);
        this.cancelUntil(bt);
        const ci = this.addLearnt(learnt, lbd);
        this.enqueue(learnt[0], ci);
        since++;
        lbdSumAll += lbd;
        if (lbdQCount === 50) lbdQSum -= lbdQ[lbdQHead]; else lbdQCount++;
        lbdQ[lbdQHead] = lbd; lbdQSum += lbd; lbdQHead = (lbdQHead + 1) % 50;
        if (this.conflicts >= maxConflicts || this.props >= maxProps) return null;
        if (this.conflicts >= reduceAt) { this.reduceDB(); reduceAt = this.conflicts + 1500; }
        const glucoseRestart = since >= 50 && lbdQCount === 50 && (lbdQSum / 50) > (lbdSumAll / this.conflicts) * 1.2;
        if (glucoseRestart || since >= budget * 4) {
          this.cancelUntil(0); restart++; budget = this.luby(restart) * 100; since = 0;
        }
      } else {
        let v = -1;
        while (this.heapC.length) { const cand = this.heapPop(this.heapC, this.posC); if (this.assign[cand] === 0) { v = cand; break; } }
        if (v === -1) while (this.heapA.length) { const cand = this.heapPop(this.heapA, this.posA); if (this.assign[cand] === 0) { v = cand; break; } }
        if (v === -1) return true;
        this.trailLim.push(this.trail.length);
        this.enqueue(this.phase[v] === 1 ? v : -v, -1);
      }
    }
  }
}
function gridText(p, grid) {
  let out = '';
  for (let r = 0; r < p.H; r++) {
    let row = '';
    for (let c = 0; c < p.W; c++) row += grid[r * p.W + c] === F ? '#' : '.';
    out += row + '\n';
  }
  return out;
}
const TOTAL_WORK = 1_150_000_000;
const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let ids = [];
try { ids = readdirSync(inDir).filter(d => existsSync(join(inDir, d, 'puzzle.txt'))).sort(); } catch { ids = []; }
const runners = [];
for (const id of ids) {
  try {
    const p = parsePuzzle(readFileSync(join(inDir, id, 'puzzle.txt'), 'utf8'));
    runners.push({ id, p, s: new Solver(p) });
  } catch {
    try {
      const lines = readFileSync(join(inDir, id, 'puzzle.txt'), 'utf8').split('\n');
      const [W0, H0] = lines[0].split(/\s+/).map(Number);
      const W = Math.min(Math.max(W0 | 0, 0), 100), H = Math.min(Math.max(H0 | 0, 0), 100);
      mkdirSync(join(outDir, id), { recursive: true });
      writeFileSync(join(outDir, id, 'solution.txt'), W > 0 && H > 0 && W * H <= 8000 ? Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n' : '.\n');
    } catch {}
  }
}
const weights = runners.map(r => Math.pow(r.p.W * r.p.H, 1.3));
const wSum = weights.reduce((a, b) => a + b, 0) || 1;
let spent = 0;
for (let pass = 0; pass < 12; pass++) {
  const unsolved = runners.filter(r => !r.s.solvedFlag && !r.s.dead);
  if (!unsolved.length) break;
  for (const r of unsolved) {
    const share = pass === 0 ? TOTAL_WORK * weights[runners.indexOf(r)] / wSum : Math.min((TOTAL_WORK - spent) / unsolved.length, TOTAL_WORK * 0.35);
    const cap = r.s.work + Math.max(share, 5_000_000);
    const before = r.s.work;
    try { r.s.solve(Math.min(cap, r.s.work + (TOTAL_WORK - spent))); } catch { r.s.dead = true; }
    r.s.coreCdcl = null; r.s.coreSnap = null;
    if (r.s.solvedFlag || r.s.dead) r.s.decCdcl = null;
    spent += r.s.work - before;
    if (spent >= TOTAL_WORK) break;
  }
  if (spent >= TOTAL_WORK) break;
}
for (const r of runners) {
  try {
    mkdirSync(join(outDir, r.id), { recursive: true });
    writeFileSync(join(outDir, r.id, 'solution.txt'), gridText(r.p, r.s.grid));
  } catch {}
}

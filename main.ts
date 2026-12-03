// Nonogram solver — make.fun, "Build the best nonogram solver" (nonogram-solver-01-run-20261202).
//
// One run answers a whole set: for every <id> under the input dir it reads puzzle.txt and
// writes solution.txt under the output dir. Each puzzle is attacked in layers:
//   1. Line solving: a DP over each clue's block placements settles the cells all
//      consistent placements agree on, rows and columns to a fixed point.
//   2. Belief decimation: rows and columns pass odds messages back and forth (each line's
//      placements weighted by the crossing lines' odds), sharpening a fill probability per
//      cell; cells past 99.99% are fixed in small guarded groups (a group that contradicts
//      under line solving is split until the bad fixes are isolated and skipped), and every
//      round's grid is snapshotted for the search below.
//   3. Row repair: a local search holding every row at an exact placement of its clue while
//      it descends the columns' edit-distance cost, with iterated perturbation kicks; a soft
//      variant holds only propagation-settled cells and may overrule decimation's fixes.
//   4. Probing search down the snapshot ladder, latest first; belief-guided and plain
//      depth-first fallbacks after that.
// All budgets are counted in line solves and guesses, never in seconds, and nothing reads
// the clock, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0;
const F = 1;
const E = 2;

function makeSolver(P) {
  const maxN = Math.max(P.W, P.H);
  let maxM = 0;
  for (const c of P.rows) maxM = Math.max(maxM, c.length);
  for (const c of P.cols) maxM = Math.max(maxM, c.length);
  const stride = maxN + 1;
  return {
    P,
    stride,
    fwd: new Uint8Array((maxM + 1) * stride),
    end: new Uint8Array((maxM + 1) * stride),
    bwd: new Uint8Array((maxM + 1) * stride),
    cf: new Float64Array((maxM + 1) * stride),
    ce: new Float64Array((maxM + 1) * stride),
    cb: new Float64Array((maxM + 1) * stride),
    noE: new Int32Array(maxN + 1),
    mark: new Int32Array(maxN + 1),
    line: new Int8Array(maxN),
    out: new Int8Array(maxN),
    po: new Float64Array(maxN + 1),
    fw: new Float64Array(maxN),
    adj: new Float64Array(maxN),
    msgR: null,
    msgC: null,
  };
}

function solveLine(S, cells, clue, out) {
  const n = cells.length;
  const m = clue.length;
  const W = S.stride;
  const fwd = S.fwd;
  const end = S.end;
  const bwd = S.bwd;
  const noE = S.noE;
  const mark = S.mark;
  if (m === 0) {
    for (let i = 0; i < n; i++) {
      if (cells[i] === F) return false;
      out[i] = E;
    }
    return true;
  }
  let sum = 0;
  for (let k = 0; k < m; k++) sum += clue[k];
  if (sum + m - 1 === n) {
    let i = 0;
    for (let k = 0; k < m; k++) {
      for (let j = 0; j < clue[k]; j++, i++) {
        if (cells[i] === E) return false;
        out[i] = F;
      }
      if (k + 1 < m) {
        if (cells[i] === F) return false;
        out[i] = E;
        i++;
      }
    }
    return true;
  }
  for (let i = 0; i < n; i++) noE[i + 1] = noE[i] + (cells[i] === E ? 1 : 0);
  const fits = (s, e) => noE[e] - noE[s] === 0;
  fwd.fill(0, 0, (m + 1) * W);
  end.fill(0, 0, (m + 1) * W);
  bwd.fill(0, 0, (m + 1) * W);

  fwd[0] = 1;
  for (let i = 1; i <= n; i++) {
    const gap = cells[i - 1] !== F;
    for (let k = 0; k <= m; k++) {
      if (gap && (fwd[k * W + i - 1] || end[k * W + i - 1])) fwd[k * W + i] = 1;
    }
    for (let k = 1; k <= m; k++) {
      const s = i - clue[k - 1];
      if (s >= 0 && fits(s, i) && fwd[(k - 1) * W + s]) end[k * W + i] = 1;
    }
  }
  if (!fwd[m * W + n] && !end[m * W + n]) return false;

  bwd[m * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const gap = cells[i] !== F;
    for (let k = 0; k <= m; k++) if (gap && bwd[k * W + i + 1]) bwd[k * W + i] = 1;
    for (let k = 0; k < m; k++) {
      const e = i + clue[k];
      if (e > n || !fits(i, e)) continue;
      if (e === n ? k + 1 === m : cells[e] !== F && bwd[(k + 1) * W + e + 1]) bwd[k * W + i] = 1;
    }
  }

  mark.fill(0, 0, n + 1);
  for (let k = 0; k < m; k++) {
    const len = clue[k];
    for (let s = 0; s + len <= n; s++) {
      if (!fwd[k * W + s] || !fits(s, s + len)) continue;
      const e = s + len;
      if (e === n ? k + 1 === m : cells[e] !== F && bwd[(k + 1) * W + e + 1]) {
        mark[s]++;
        mark[e]--;
      }
    }
  }
  let cover = 0;
  for (let c = 0; c < n; c++) {
    cover += mark[c];
    const canFill = cover > 0;
    let canEmpty = false;
    if (cells[c] !== F) {
      for (let k = 0; k <= m; k++) {
        if ((fwd[k * W + c] || end[k * W + c]) && bwd[k * W + c + 1]) {
          canEmpty = true;
          break;
        }
      }
    }
    if (!canFill && !canEmpty) return false;
    out[c] = canFill && canEmpty ? U : canFill ? F : E;
  }
  return true;
}

function lineOk(cells, clue) {
  let run = 0;
  let j = 0;
  for (let i = 0; i <= cells.length; i++) {
    if (i < cells.length && cells[i] === F) run++;
    else if (run > 0) {
      if (clue[j++] !== run) return false;
      run = 0;
    }
  }
  return j === clue.length;
}

function propagate(S, grid, rowDirty, colDirty, budget) {
  const { W, H, rows, cols } = S.P;
  const line = S.line;
  const out = S.out;
  let moved = true;
  while (moved) {
    moved = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let open = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x];
        if (line[x] === U) open++;
      }
      if (!open) {
        if (!lineOk(line.subarray(0, W), rows[y])) return 'contradiction';
        continue;
      }
      if (budget.work <= 0) return 'stuck';
      budget.work--;
      if (!solveLine(S, line.subarray(0, W), rows[y], out)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (out[x] !== line[x]) {
          grid[y * W + x] = out[x];
          colDirty[x] = 1;
          moved = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let open = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === U) open++;
      }
      if (!open) {
        if (!lineOk(line.subarray(0, H), cols[x])) return 'contradiction';
        continue;
      }
      if (budget.work <= 0) return 'stuck';
      budget.work--;
      if (!solveLine(S, line.subarray(0, H), cols[x], out)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (out[y] !== line[y]) {
          grid[y * W + x] = out[y];
          rowDirty[y] = 1;
          moved = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(S.P, grid) ? 'solved' : 'contradiction';
}

/** A full grid (no unknowns) against every clue, recomputed from the cells. */
function verify(P, grid) {
  const { W, H, rows, cols } = P;
  const match = (cells, clue) => {
    let run = 0;
    let j = 0;
    for (let i = 0; i <= cells.length; i++) {
      if (i < cells.length && cells[i] === F) run++;
      else if (run > 0) {
        if (clue[j++] !== run) return false;
        run = 0;
      }
    }
    return j === clue.length;
  };
  const col = new Int8Array(H);
  for (let y = 0; y < H; y++) if (!match(grid.subarray(y * W, (y + 1) * W), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!match(col, cols[x])) return false;
  }
  return true;
}

function wcountLine(S, cells, clue, odds, post) {
  const n = cells.length;
  const m = clue.length;
  const W = S.stride;
  const cf = S.cf;
  const ce = S.ce;
  const cb = S.cb;
  const noE = S.noE;
  for (let i = 0; i < n; i++) noE[i + 1] = noE[i] + (cells[i] === E ? 1 : 0);
  const fits = (s, e) => noE[e] - noE[s] === 0;
  const po = S.po;
  const adj = S.adj;
  let lsum = 0;
  for (let i = 0; i < n; i++) {
    adj[i] = Math.min(1e3, Math.max(1e-3, odds[i]));
    lsum += Math.log(adj[i]);
  }
  const g = Math.exp(lsum / n);
  po[0] = 1;
  for (let i = 0; i < n; i++) po[i + 1] = po[i] * (adj[i] / g);
  const bw = (s, e) => po[e] / po[s];
  cf.fill(0, 0, (m + 1) * W);
  ce.fill(0, 0, (m + 1) * W);
  cb.fill(0, 0, (m + 1) * W);
  cf[0] = 1;
  for (let i = 1; i <= n; i++) {
    const gap = cells[i - 1] !== F;
    for (let k = 0; k <= m; k++) if (gap) cf[k * W + i] = cf[k * W + i - 1] + ce[k * W + i - 1];
    for (let k = 1; k <= m; k++) {
      const s = i - clue[k - 1];
      if (s >= 0 && fits(s, i)) ce[k * W + i] = cf[(k - 1) * W + s] * bw(s, i);
    }
  }
  const total = cf[m * W + n] + ce[m * W + n];
  if (total === 0) return 0;
  cb[m * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const gap = cells[i] !== F;
    for (let k = 0; k <= m; k++) {
      let ways = gap ? cb[k * W + i + 1] : 0;
      if (k < m) {
        const e = i + clue[k];
        if (e <= n && fits(i, e)) {
          ways += (e === n ? (k + 1 === m ? 1 : 0) : cells[e] !== F ? cb[(k + 1) * W + e + 1] : 0) * bw(i, e);
        }
      }
      cb[k * W + i] = ways;
    }
  }
  const fw = S.fw;
  fw.fill(0, 0, n);
  for (let k = 0; k < m; k++) {
    const len = clue[k];
    for (let s = 0; s + len <= n; s++) {
      const left = cf[k * W + s];
      if (!left || !fits(s, s + len)) continue;
      const e = s + len;
      const right = e === n ? (k + 1 === m ? 1 : 0) : cells[e] !== F ? cb[(k + 1) * W + e + 1] : 0;
      if (!right) continue;
      const w = left * right * bw(s, e);
      for (let c = s; c < e; c++) fw[c] += w;
    }
  }
  for (let c = 0; c < n; c++) {
    let ew = 0;
    if (cells[c] !== F) {
      for (let k = 0; k <= m; k++) {
        const left = cf[k * W + c] + ce[k * W + c];
        if (left) ew += left * cb[k * W + c + 1];
      }
    }
    const tot = fw[c] + ew;
    post[c] = tot > 0 ? fw[c] / tot : 0.5;
  }
  return total;
}

function believe(S, grid, rounds, budget) {
  const { W, H, rows, cols } = S.P;
  const N = W * H;
  if (!S.msgR) {
    S.msgR = new Float64Array(N).fill(1);
    S.msgC = new Float64Array(N).fill(1);
  }
  const msgR = S.msgR;
  const msgC = S.msgC;
  const odds = new Float64Array(Math.max(W, H));
  const post = new Float64Array(Math.max(W, H));
  const line = S.line;
  const clamp = (v) => Math.min(1e6, Math.max(1e-6, v));
  for (let r = 0; r < rounds; r++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x];
        odds[x] = line[x] === U ? msgC[y * W + x] : 1;
      }
      if ((budget.work -= 2) <= 0) return null;
      if (wcountLine(S, line.subarray(0, W), rows[y], odds, post) === 0) return null;
      for (let x = 0; x < W; x++) {
        const cell = y * W + x;
        if (grid[cell] !== U) continue;
        const ext = clamp(post[x] / (1 - post[x]) / odds[x]);
        msgR[cell] = clamp(Math.exp(0.3 * Math.log(msgR[cell]) + 0.7 * Math.log(ext)));
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        odds[y] = line[y] === U ? msgR[y * W + x] : 1;
      }
      if ((budget.work -= 2) <= 0) return null;
      if (wcountLine(S, line.subarray(0, H), cols[x], odds, post) === 0) return null;
      for (let y = 0; y < H; y++) {
        const cell = y * W + x;
        if (grid[cell] !== U) continue;
        const ext = clamp(post[y] / (1 - post[y]) / odds[y]);
        msgC[cell] = clamp(Math.exp(0.3 * Math.log(msgC[cell]) + 0.7 * Math.log(ext)));
      }
    }
  }
  const bel = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (grid[i] === F) bel[i] = 1;
    else if (grid[i] === E) bel[i] = 0;
    else {
      const o = msgR[i] * msgC[i];
      bel[i] = o / (1 + o);
    }
  }
  return bel;
}

function fixBatch(S, grid, batch, budget) {
  if (!batch.length) return 'ok';
  const { W, H } = S.P;
  const snap = grid.slice();
  const rd = new Uint8Array(H);
  const cd = new Uint8Array(W);
  for (const [cell, v] of batch) {
    grid[cell] = v;
    rd[(cell / W) | 0] = 1;
    cd[cell % W] = 1;
  }
  const st = propagate(S, grid, rd, cd, budget);
  if (st === 'solved') return 'solved';
  if (st !== 'contradiction') return 'ok';
  grid.set(snap);
  if (batch.length === 1) return 'ok';
  const mid = batch.length >> 1;
  if (fixBatch(S, grid, batch.slice(0, mid), budget) === 'solved') return 'solved';
  return fixBatch(S, grid, batch.slice(mid), budget);
}

function trial(S, grid, cell, value, budget) {
  const { W, H } = S.P;
  const g = grid.slice();
  g[cell] = value;
  const rd = new Uint8Array(H);
  const cd = new Uint8Array(W);
  rd[(cell / W) | 0] = 1;
  cd[cell % W] = 1;
  const status = propagate(S, g, rd, cd, budget);
  return { grid: g, status };
}

function probe(S, grid, budget) {
  const { W, H } = S.P;
  let status = propagate(S, grid, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1), budget);
  if (status !== 'stuck') return status;
  let moved = true;
  while (moved && budget.work > 0) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== U) continue;
      const a = trial(S, grid, cell, F, budget);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(S, grid, cell, E, budget);
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (budget.work <= 0) return 'stuck';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction' || b.status === 'contradiction') {
        grid.set(a.status === 'contradiction' ? b.grid : a.grid);
        moved = true;
        continue;
      }
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          changed = true;
        }
      }
      if (changed) {
        status = propagate(S, grid, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1), budget);
        if (status !== 'stuck') return status;
        moved = true;
      }
      if (budget.work <= 0) return 'stuck';
    }
  }
  return 'stuck';
}

function branchCell(P, grid) {
  const { W, H } = P;
  let best = -1;
  let bestOpen = Infinity;
  let bestTouch = -1;
  const consider = (cell, open) => {
    const x = cell % W;
    const y = (cell / W) | 0;
    let touch = 0;
    if (x > 0 && grid[cell - 1] !== U) touch++;
    if (x + 1 < W && grid[cell + 1] !== U) touch++;
    if (y > 0 && grid[cell - W] !== U) touch++;
    if (y + 1 < H && grid[cell + W] !== U) touch++;
    if (open < bestOpen || (open === bestOpen && touch > bestTouch)) {
      best = cell;
      bestOpen = open;
      bestTouch = touch;
    }
  };
  for (let y = 0; y < H; y++) {
    let open = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) open++;
    if (open > 0 && open <= bestOpen) {
      for (let x = 0; x < W; x++) if (grid[y * W + x] === U) consider(y * W + x, open);
    }
  }
  for (let x = 0; x < W; x++) {
    let open = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) open++;
    if (open > 0 && open <= bestOpen) {
      for (let y = 0; y < H; y++) if (grid[y * W + x] === U) consider(y * W + x, open);
    }
  }
  return best;
}

function dfsProbe(S, grid, budget) {
  const status = probe(S, grid, budget);
  if (status === 'solved') return grid;
  if (status === 'contradiction' || budget.nodes <= 0 || budget.work <= 0) return null;
  budget.nodes--;
  const cell = branchCell(S.P, grid);
  for (const v of [F, E]) {
    const t = trial(S, grid, cell, v, budget);
    if (t.status === 'solved') return t.grid;
    if (t.status === 'stuck') {
      const found = dfsProbe(S, t.grid, budget);
      if (found) return found;
    }
    if (budget.nodes <= 0 || budget.work <= 0) return null;
  }
  return null;
}

function dfsBelief(S, grid, budget) {
  const status = propagate(S, grid, new Uint8Array(S.P.H).fill(1), new Uint8Array(S.P.W).fill(1), budget);
  if (status === 'solved') return grid;
  if (status === 'contradiction' || budget.nodes <= 0 || budget.work <= 0) return null;
  const bel = believe(S, grid, 3, budget);
  if (!bel) return null;
  budget.nodes--;
  let cell = -1;
  let best = -1;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== U) continue;
    const c = Math.abs(bel[i] - 0.5);
    if (c > best) {
      best = c;
      cell = i;
    }
  }
  const first = bel[cell] >= 0.5 ? F : E;
  for (const v of [first, first === F ? E : F]) {
    const next = grid.slice();
    next[cell] = v;
    const found = dfsBelief(S, next, budget);
    if (found) return found;
    if (budget.nodes <= 0 || budget.work <= 0) return null;
  }
  return null;
}

function dfsPlain(S, grid, budget) {
  const status = propagate(S, grid, new Uint8Array(S.P.H).fill(1), new Uint8Array(S.P.W).fill(1), budget);
  if (status === 'solved') return grid;
  if (status === 'contradiction' || budget.nodes <= 0 || budget.work <= 0) return null;
  budget.nodes--;
  const { W, H } = S.P;
  const cell = branchCell(S.P, grid);
  for (const v of [F, E]) {
    const next = grid.slice();
    next[cell] = v;
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    rd[(cell / W) | 0] = 1;
    cd[cell % W] = 1;
    const st = propagate(S, next, rd, cd, budget);
    if (st === 'solved') return next;
    if (st === 'stuck') {
      const found = dfsPlain(S, next, budget);
      if (found) return found;
    }
    if (budget.nodes <= 0 || budget.work <= 0) return null;
  }
  return null;
}

function capped(budget, workCap, nodesCap) {
  return {
    sub: {
      work: Math.max(0, Math.min(budget.work, workCap)),
      nodes: Math.max(0, Math.min(budget.nodes, nodesCap)),
    },
    w: Math.max(0, Math.min(budget.work, workCap)),
    n: Math.max(0, Math.min(budget.nodes, nodesCap)),
  };
}
function settle(budget, c) {
  budget.work -= c.w - Math.max(0, c.sub.work);
  budget.nodes -= c.n - Math.max(0, c.sub.nodes);
}

function lineCostArr(cells, clue) {
  const runs = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === F) run++;
    else if (run) {
      runs.push(run);
      run = 0;
    }
  }
  if (run) runs.push(run);
  const a = runs.length;
  const b = clue.length;
  if (a === 0) return clue.reduce((s, v) => s + v, 0);
  if (b === 0) return runs.reduce((s, v) => s + v, 0);
  let prev = new Int32Array(b + 1);
  let cur = new Int32Array(b + 1);
  for (let j = 0; j <= b; j++) prev[j] = j === 0 ? 0 : prev[j - 1] + clue[j - 1];
  for (let i = 1; i <= a; i++) {
    cur[0] = prev[0] + runs[i - 1];
    for (let j = 1; j <= b; j++) {
      cur[j] = Math.min(prev[j] + runs[i - 1], cur[j - 1] + clue[j - 1], prev[j - 1] + Math.abs(runs[i - 1] - clue[j - 1]));
    }
    [prev, cur] = [cur, prev];
  }
  return prev[b];
}

function bestRowPlace(P, grid, fixed, y, wF, wE) {
  const { W } = P;
  const clue = P.rows[y];
  const m = clue.length;
  const base = y * W;
  const INF = Infinity;
  const S1 = W + 1;
  const f = new Float64Array((m + 1) * S1).fill(INF);
  const g = new Float64Array((m + 1) * S1).fill(INF);
  const pf = new Int8Array((m + 1) * S1);
  const pg = new Int32Array((m + 1) * S1).fill(-1);
  const preF = new Float64Array(W + 1);
  for (let x = 0; x < W; x++) preF[x + 1] = preF[x] + wF[x];
  const badE = new Int32Array(W + 1);
  const badF = new Int32Array(W + 1);
  for (let x = 0; x < W; x++) {
    const c = grid[base + x];
    badE[x + 1] = badE[x] + (fixed[base + x] && c === E ? 1 : 0);
    badF[x + 1] = badF[x] + (fixed[base + x] && c === F ? 1 : 0);
  }
  f[0] = 0;
  for (let i = 1; i <= W; i++) {
    for (let k = 0; k <= m; k++) {
      if (k >= 1) {
        const s = i - clue[k - 1];
        if (s >= 0 && f[(k - 1) * S1 + s] < INF && badE[i] - badE[s] === 0) {
          g[k * S1 + i] = f[(k - 1) * S1 + s] + (preF[i] - preF[s]);
          pg[k * S1 + i] = s;
        }
      }
      const prevF = f[k * S1 + i - 1];
      const prevG = g[k * S1 + i - 1];
      const prev = Math.min(prevF, prevG);
      if (prev < INF && badF[i] - badF[i - 1] === 0) {
        f[k * S1 + i] = prev + wE[i - 1];
        pf[k * S1 + i] = prevG < prevF ? 1 : 0;
      }
    }
  }
  let inG = g[m * S1 + W] < f[m * S1 + W];
  const cost = inG ? g[m * S1 + W] : f[m * S1 + W];
  if (cost === INF) return null;
  const cells = new Int8Array(W).fill(E);
  let i = W;
  let k = m;
  while (i > 0) {
    if (inG) {
      const s = pg[k * S1 + i];
      if (s < 0) return null;
      for (let x = s; x < i; x++) cells[x] = F;
      i = s;
      k -= 1;
      inG = false;
    } else {
      cells[i - 1] = E;
      inG = pf[k * S1 + i] === 1;
      i -= 1;
    }
  }
  if (k !== 0) return null;
  return { cost, cells };
}

function repairSolve(S, startGrid, bel, seedInit, ilsCap, fixedGrid) {
  const P = S.P;
  const { W, H, cols } = P;
  const grid = startGrid.slice();
  const fixed = new Uint8Array(grid.length);
  const fixSrc = fixedGrid ?? startGrid;
  for (let i = 0; i < grid.length; i++) fixed[i] = fixSrc[i] !== U ? 1 : 0;
  for (let i = 0; i < grid.length; i++) if (fixed[i]) grid[i] = fixSrc[i];
  const colArr = new Int8Array(H);
  const colCost = new Int32Array(W);
  const colCostWith = (x, ySet, v) => {
    for (let y = 0; y < H; y++) colArr[y] = y === ySet ? v : grid[y * W + x];
    return lineCostArr(colArr, cols[x]);
  };
  const refresh = () => {
    let t = 0;
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colArr[y] = grid[y * W + x];
      colCost[x] = lineCostArr(colArr, cols[x]);
      t += colCost[x];
    }
    return t;
  };
  let seed = seedInit;
  const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x80000000;
  const wF = new Float64Array(W);
  const wE = new Float64Array(W);
  const weights = (y, noise) => {
    for (let x = 0; x < W; x++) {
      const c = y * W + x;
      if (fixed[c]) {
        wF[x] = grid[c] === F ? colCostWith(x, y, F) : 1e9;
        wE[x] = grid[c] === E ? colCostWith(x, y, E) : 1e9;
      } else if (noise > 0) {
        wF[x] = colCostWith(x, y, F) + rnd() * noise;
        wE[x] = colCostWith(x, y, E) + rnd() * noise;
      } else {
        wF[x] = colCostWith(x, y, F);
        wE[x] = colCostWith(x, y, E);
      }
    }
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const c = y * W + x;
      if (fixed[c]) {
        wF[x] = fixSrc[c] === F ? 0 : 1e9;
        wE[x] = fixSrc[c] === E ? 0 : 1e9;
      } else if (bel) {
        const b = Math.min(0.999, Math.max(0.001, bel[c]));
        wF[x] = -Math.log(b);
        wE[x] = -Math.log(1 - b);
        if (startGrid[c] === F) wF[x] = Math.max(0, wF[x] - 2.5);
        else if (startGrid[c] === E) wE[x] = Math.max(0, wE[x] - 2.5);
      } else {
        wF[x] = 0;
        wE[x] = 0;
      }
    }
    const r = bestRowPlace(P, grid, fixed, y, wF, wE);
    if (!r) return { grid: null, best: Infinity };
    grid.set(r.cells, y * W);
  }
  let total = refresh();
  let best = total;
  let bestGrid = grid.slice();
  const descend = () => {
    let improved = 1;
    let guard = 0;
    while (improved > 0 && total > 0 && guard++ < 25) {
      improved = 0;
      const order = Array.from({ length: H }, (_, i) => i);
      for (let i = H - 1; i > 0; i--) {
        const j = Math.floor(rnd() * (i + 1));
        [order[i], order[j]] = [order[j], order[i]];
      }
      for (const y of order) {
        weights(y, 0);
        const r = bestRowPlace(P, grid, fixed, y, wF, wE);
        if (!r) continue;
        let newTotal = 0;
        for (let x = 0; x < W; x++) newTotal += r.cells[x] === F ? wF[x] : wE[x];
        if (newTotal < total) {
          total = newTotal;
          improved++;
          grid.set(r.cells, y * W);
          for (let x = 0; x < W; x++) colCost[x] = r.cells[x] === F ? wF[x] : wE[x];
        }
      }
      if (total < best) {
        best = total;
        bestGrid = grid.slice();
      }
    }
  };
  descend();
  for (let ils = 0; ils < ilsCap && total > 0; ils++) {
    grid.set(bestGrid);
    total = refresh();
    const kRows = 4 + Math.floor(rnd() * 10);
    for (let kk = 0; kk < kRows; kk++) {
      const y = Math.floor(rnd() * H);
      weights(y, 14);
      const r = bestRowPlace(P, grid, fixed, y, wF, wE);
      if (r) grid.set(r.cells, y * W);
    }
    total = refresh();
    descend();
  }
  return { grid: total === 0 ? grid : null, best };
}

function solvePuzzle(S, budget) {
  const { W, H } = S.P;
  const grid = new Int8Array(W * H);
  const settled = () => grid.reduce((a, c) => a + (c !== U ? 1 : 0), 0);
  const snaps = [];
  let belLast = null;
  const dec = capped(budget, budget.work * 0.45, budget.nodes);
  const db = dec.sub;
  for (let round = 0; round < 8; round++) {
    const settledBefore = settled();
    const st = propagate(S, grid, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1), db);
    if (st === 'solved') {
      settle(budget, dec);
      return grid;
    }
    if (st === 'contradiction') break;
    const bel = believe(S, grid, 25, db);
    if (!bel) break;
    belLast = bel;
    const cand = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== U) continue;
      if (bel[i] > 0.9999) cand.push([bel[i], i, F]);
      else if (bel[i] < 0.0001) cand.push([1 - bel[i], i, E]);
    }
    if (!cand.length) break;
    cand.sort((a, b) => b[0] - a[0]);
    snaps.push(grid.slice());
    let fbResult = 'ok';
    for (let gi = 0; gi < cand.length && db.work > 0; gi += 40) {
      const group = cand.slice(gi, gi + 40).map((c) => [c[1], c[2]]);
      if (fixBatch(S, grid, group, db) === 'solved') {
        fbResult = 'solved';
        break;
      }
    }
    if (fbResult === 'solved') {
      settle(budget, dec);
      return grid;
    }
    if (settled() === settledBefore) break;
    if (db.work <= 0) break;
  }
  settle(budget, dec);
  if (budget.work > 0) {
    const r1 = repairSolve(S, grid, belLast, 123456789 + W * 1000 + H, 20);
    budget.work -= 50000;
    if (r1.grid && verify(S.P, r1.grid)) return r1.grid;
    if (r1.best <= 12 && budget.work > 0) {
      const r2 = repairSolve(S, grid, belLast, 987654321 + W * 1000 + H, 60);
      budget.work -= 80000;
      if (r2.grid && verify(S.P, r2.grid)) return r2.grid;
    } else if (r1.best <= 40 && budget.work > 0) {
      const r2 = repairSolve(S, grid, belLast, 987654321 + W * 1000 + H, 20);
      budget.work -= 50000;
      if (r2.grid && verify(S.P, r2.grid)) return r2.grid;
    }
    if (snaps.length && r1.best <= 100 && budget.work > 0) {
      const r3 = repairSolve(S, grid, belLast, 555555555 + W * 1000 + H, 20, snaps[0]);
      budget.work -= 50000;
      if (r3.grid && verify(S.P, r3.grid)) return r3.grid;
    }
  }
  const ladder = [grid];
  for (let i = snaps.length - 1; i >= 0; i--) ladder.push(snaps[i]);
  const seen = new Set();
  for (let li = 0; li < ladder.length; li++) {
    const start = ladder[li];
    const key = start.reduce((a, c) => a + (c !== U ? 1 : 0), 0);
    if (seen.has(key)) continue;
    seen.add(key);
    if (budget.work <= 0 || budget.nodes <= 0) break;
    if (key < W * H * 0.25) continue;
    const share = li === 0 ? 0.85 : 0.6;
    const c = capped(budget, budget.work * share, budget.nodes * 0.9);
    const found = dfsProbe(S, start.slice(), c.sub);
    settle(budget, c);
    if (found) return found;
    if (li === 0 && c.n - Math.max(0, c.sub.nodes) > c.n * 0.25) break;
  }
  if (budget.work > 0 && budget.nodes > 0) {
    const c = capped(budget, budget.work * 0.4, 250);
    const found = dfsBelief(S, grid.slice(), c.sub);
    settle(budget, c);
    if (found) return found;
  }
  {
    const c = capped(budget, budget.work, 300);
    const found = dfsPlain(S, grid.slice(), c.sub);
    settle(budget, c);
    if (found) return found;
  }
  if (budget.work > 0 && budget.nodes > 0) {
    const c = capped(budget, budget.work * 0.5, 200);
    const found = dfsBelief(S, new Int8Array(W * H), c.sub);
    settle(budget, c);
    if (found) return found;
  }
  const c2 = capped(budget, budget.work, 300);
  const found = dfsPlain(S, new Int8Array(W * H), c2.sub);
  settle(budget, c2);
  return found;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(' ').map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const jobs = [];
let totalArea = 0;
for (const id of readdirSync(INPUT).sort()) {
  let text;
  try {
    text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue;
  }
  const P = parsePuzzle(text);
  jobs.push({ id, P });
  totalArea += P.W * P.H;
}
const pool = { work: 300000 + totalArea * 90, nodes: 400 + totalArea };

for (const { id, P } of jobs) {
  const S = makeSolver(P);
  const budget = {
    work: Math.min(pool.work, 110000 + P.W * P.H * 75),
    nodes: Math.min(pool.nodes, 300 + P.W * P.H),
  };
  const spentWork = budget.work;
  const spentNodes = budget.nodes;
  let grid = solvePuzzle(S, budget);
  pool.work -= spentWork - budget.work;
  pool.nodes -= spentNodes - budget.nodes;
  if (!grid) {
    grid = new Int8Array(P.W * P.H);
    const scratch = { work: 20000, nodes: 0 };
    propagate(S, grid, new Uint8Array(P.H).fill(1), new Uint8Array(P.W).fill(1), scratch);
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) grid[i] = E;
  }
  const rowsOut = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += grid[y * P.W + x] === F ? '#' : '.';
    rowsOut.push(row);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), rowsOut.join('\n') + '\n');
}

// Rubik's Cube solver for make.fun rubiks-cube-solver-01.
//
// A from-scratch implementation of Kociemba's two-phase algorithm.
//   Phase 1: reach the subgroup G1 = <U, D, R2, L2, F2, B2> (all corners and
//   edges oriented, UD-slice edges in the slice), guided by exact pruning
//   tables for corner twist (2187), edge flip (2048) and slice position (495),
//   combined pairwise (slice x twist, slice x flip, twist x flip) for a
//   tighter phase-1 lower bound.
//   Phase 2: solve inside G1, guided by exact pruning tables for corner
//   permutation (40320), UD-edge permutation (40320) and slice permutation (24),
//   combined pairwise (corner x slice, edge x slice).
// All tables are generated at startup by BFS from the solved state, so the
// repository ships no lookup data. The search is a deterministic IDA* over
// total solution length, budgeted by node count only (never by wall clock),
// so two runs produce byte-identical output. Phase-1 enumeration stops
// early enough to leave node budget for the phase-2 triage of the G1
// states it collected; without that reserve the collected states would
// be discarded untried when the enumeration hit its budget.
//
// Cube model: Kociemba facelet order U R F D L B; corners
// URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges
// UR UF UL UB DR DF DL DB FR FL BL BR (0..11). A move is face*3+power,
// power 0 = quarter turn clockwise, 1 = half turn, 2 = counter-quarter.
// Applying a move: new[to] = old[move.perm[to]], with the orientation delta
// added (mod 3 corners, mod 2 edges).

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
const FACES = 'URFDLB';
// The six face turns: corner/edge permutations and orientation deltas.
export const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const INV = new Array(18); // inverse of each of the 18 moves (pow 0<->2, pow 1<->1)
for (let m = 0; m < 18; m++) INV[m] = ((m / 3) | 0) * 3 + ((2 - (m % 3)) % 3);
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face
// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2 (the generators of G1).
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelet positions of each corner / edge (facelet index = 9*face + 0..8).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-char facelet string into cubie form, or null if it names no cube.
export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FACELET[i][ori]];
    const b = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Apply move m (0..17) to a cubie state in place (used for verification).
export function applyToCube(st, m) {
  const mv = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  const { cp, co, ep, eo } = st;
  const tcp = new Array(8), tco = new Array(8), tep = new Array(12), teo = new Array(12);
  for (let k = 0; k < times; k++) {
    for (let to = 0; to < 8; to++) { tcp[to] = cp[mv.cp[to]]; tco[to] = (co[mv.cp[to]] + mv.co[to]) % 3; }
    for (let i = 0; i < 8; i++) { cp[i] = tcp[i]; co[i] = tco[i]; }
    for (let to = 0; to < 12; to++) { tep[to] = ep[mv.ep[to]]; teo[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2; }
    for (let i = 0; i < 12; i++) { ep[i] = tep[i]; eo[i] = teo[i]; }
  }
}

export function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function binom(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}
// Factorial number system: permutation (distinct values 0..n-1) <-> index.
export function permToIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
export function indexToPerm(idx, n, out) {
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    let c = -1;
    for (let v = 0; v < n; v++) {
      if (!used[v]) { c++; if (c === d) { out[i] = v; used[v] = true; break; } }
    }
  }
  return out;
}

// Coordinates of a cubie state.
export function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
export function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
export function sliceOf(ep) {
  let a = -1, b = -1, c = -1, d = -1;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { if (a < 0) a = i; else if (b < 0) b = i; else if (c < 0) c = i; else d = i; }
  }
  // Combinatorial index of the four slice-edge positions, flipped so the
  // solved state (slice edges in the slice, positions 8,9,10,11) is 0.
  return 494 - (binom(a, 1) + binom(b, 2) + binom(c, 3) + binom(d, 4));
}
export function cpIndex(cp) { return permToIndex(cp, 8); }
// UD edges (0..7) over the UD slots (0..7); only defined inside G1.
export function epIndex(ep) { return permToIndex(ep.slice(0, 8), 8); }
// Slice edges (8..11) over the slice slots (8..11); only defined inside G1.
export function slpIndex(ep) { return permToIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }

// ---------------------------------------------------------------- tables
export let twistMove, flipMove, sliceMove, cpMove, epMove, slpMove;
export let twistD, flipD, sliceD, cpD, epD, slpD;
export let sliceTwistD, sliceFlipD, twistFlipD;
export let cpSlpD, epSlpD;

export function buildTables() {
  // --- twist move table (2187 x 18) ---
  twistMove = new Uint16Array(2187 * 18);
  {
    const co = new Array(8), w = new Array(8), tmp = new Array(8);
    for (let t = 0; t < 2187; t++) {
      let x = t;
      for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = (x / 3) | 0; }
      let s = 0; for (let i = 0; i < 7; i++) s += co[i];
      co[7] = (3 - (s % 3)) % 3;
      for (let m = 0; m < 18; m++) {
        const mv = BASIC[(m / 3) | 0];
        const times = (m % 3) + 1;
        for (let i = 0; i < 8; i++) w[i] = co[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 8; i++) tmp[i] = w[i];
          for (let to = 0; to < 8; to++) w[to] = (tmp[mv.cp[to]] + mv.co[to]) % 3;
        }
        let idx = 0; for (let i = 0; i < 7; i++) idx = idx * 3 + w[i];
        twistMove[t * 18 + m] = idx;
      }
    }
  }
  // --- flip move table (2048 x 18) ---
  flipMove = new Uint16Array(2048 * 18);
  {
    const eo = new Array(12), w = new Array(12), tmp = new Array(12);
    for (let f = 0; f < 2048; f++) {
      let x = f;
      for (let i = 10; i >= 0; i--) { eo[i] = x % 2; x = (x / 2) | 0; }
      let s = 0; for (let i = 0; i < 11; i++) s += eo[i];
      eo[11] = s % 2;
      for (let m = 0; m < 18; m++) {
        const mv = BASIC[(m / 3) | 0];
        const times = (m % 3) + 1;
        for (let i = 0; i < 12; i++) w[i] = eo[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = w[i];
          for (let to = 0; to < 12; to++) w[to] = (tmp[mv.ep[to]] + mv.eo[to]) % 2;
        }
        let idx = 0; for (let i = 0; i < 11; i++) idx = idx * 2 + w[i];
        flipMove[f * 18 + m] = idx;
      }
    }
  }
  // --- slice move table (495 x 18) ---
  sliceMove = new Uint16Array(495 * 18);
  {
    const ep = new Array(12), w = new Array(12), tmp = new Array(12);
    for (let s = 0; s < 495; s++) {
      // decode s into the four slice-edge positions a<b<c<d
      // (sliceOf stores 494 - raw, so the raw combinadic index is 494 - s)
      let rem = 494 - s, d = 11;
      while (binom(d, 4) > rem) d--;
      rem -= binom(d, 4);
      let c = d - 1;
      while (binom(c, 3) > rem) c--;
      rem -= binom(c, 3);
      let b = c - 1;
      while (binom(b, 2) > rem) b--;
      rem -= binom(b, 2);
      const a = rem;
      const pos = [a, b, c, d];
      // representative: slice edges 8..11 at pos, UD edges 0..7 elsewhere in order
      let ri = 0;
      for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? 8 + pos.indexOf(i) : ri++;
      for (let m = 0; m < 18; m++) {
        const mv = BASIC[(m / 3) | 0];
        const times = (m % 3) + 1;
        for (let i = 0; i < 12; i++) w[i] = ep[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = w[i];
          for (let to = 0; to < 12; to++) w[to] = tmp[mv.ep[to]];
        }
        sliceMove[s * 18 + m] = sliceOf(w);
      }
    }
  }
  // --- phase-2 move tables over the 10 G1 moves ---
  cpMove = new Uint16Array(40320 * 10);
  {
    const cp = new Array(8), w = new Array(8), tmp = new Array(8);
    for (let c = 0; c < 40320; c++) {
      indexToPerm(c, 8, cp);
      for (let g = 0; g < 10; g++) {
        const mv = BASIC[(G1[g] / 3) | 0];
        const times = (G1[g] % 3) + 1;
        for (let i = 0; i < 8; i++) w[i] = cp[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 8; i++) tmp[i] = w[i];
          for (let to = 0; to < 8; to++) w[to] = tmp[mv.cp[to]];
        }
        cpMove[c * 10 + g] = permToIndex(w, 8);
      }
    }
  }
  epMove = new Uint16Array(40320 * 10);
  {
    const ep = new Array(12), w = new Array(12), tmp = new Array(12), perm = new Array(8);
    for (let e = 0; e < 40320; e++) {
      indexToPerm(e, 8, perm);
      for (let i = 0; i < 8; i++) ep[i] = perm[i];
      for (let i = 8; i < 12; i++) ep[i] = i;
      for (let g = 0; g < 10; g++) {
        const mv = BASIC[(G1[g] / 3) | 0];
        const times = (G1[g] % 3) + 1;
        for (let i = 0; i < 12; i++) w[i] = ep[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = w[i];
          for (let to = 0; to < 12; to++) w[to] = tmp[mv.ep[to]];
        }
        epMove[e * 10 + g] = permToIndex(w.slice(0, 8), 8);
      }
    }
  }
  slpMove = new Uint8Array(24 * 10);
  {
    const ep = new Array(12), w = new Array(12), tmp = new Array(12), perm = new Array(4);
    for (let p = 0; p < 24; p++) {
      indexToPerm(p, 4, perm);
      for (let i = 0; i < 8; i++) ep[i] = i;
      for (let i = 8; i < 12; i++) ep[i] = 8 + perm[i - 8];
      for (let g = 0; g < 10; g++) {
        const mv = BASIC[(G1[g] / 3) | 0];
        const times = (G1[g] % 3) + 1;
        for (let i = 0; i < 12; i++) w[i] = ep[i];
        for (let k = 0; k < times; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = w[i];
          for (let to = 0; to < 12; to++) w[to] = tmp[mv.ep[to]];
        }
        slpMove[p * 10 + g] = permToIndex([w[8] - 8, w[9] - 8, w[10] - 8, w[11] - 8], 4);
      }
    }
  }
  // --- pruning (exact distance) tables by BFS from solved ---
  twistD = bfs(twistMove, 18, 2187);
  flipD = bfs(flipMove, 18, 2048);
  sliceD = bfs(sliceMove, 18, 495);
  cpD = bfs(cpMove, 10, 40320);
  epD = bfs(epMove, 10, 40320);
  slpD = bfs(slpMove, 10, 24);
  // --- combined phase-1 pruning tables (exact distance in the product
  // coordinate space, a much tighter lower bound than max of the parts) ---
  sliceTwistD = new Uint8Array(495 * 2187);
  bfsCombined(sliceTwistD, 2187, sliceMove, twistMove);
  sliceFlipD = new Uint8Array(495 * 2048);
  bfsCombined(sliceFlipD, 2048, sliceMove, flipMove);
  // --- twist x flip (the third pair table: exact distance in the
  // twist/flip product space; maxing it with the two slice tables
  // tightens the phase-1 lower bound wherever twist and flip interact) ---
  twistFlipD = new Uint8Array(2187 * 2048);
  bfsCombined(twistFlipD, 2048, twistMove, flipMove);
  // --- combined phase-2 pruning tables (corner/edge perm x slice perm) ---
  cpSlpD = new Uint8Array(40320 * 24);
  bfsCombined10(cpSlpD, 24, cpMove, slpMove);
  epSlpD = new Uint8Array(40320 * 24);
  bfsCombined10(epSlpD, 24, epMove, slpMove);
}

function bfs(moveTable, nMoves, nStates) {
  const depth = new Uint8Array(nStates).fill(255);
  const queue = new Int32Array(nStates);
  depth[0] = 0;
  queue[0] = 0;
  let qh = 0, qt = 1;
  while (qh < qt) {
    const cur = queue[qh++];
    const nd = depth[cur] + 1;
    const base = cur * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nxt = moveTable[base + m];
      if (depth[nxt] === 255) { depth[nxt] = nd; queue[qt++] = nxt; }
    }
  }
  return depth;
}

// BFS over a product coordinate space: state = a*nB + b, moves act on both
// coordinates via their own move tables. The result is the exact distance
// in the product space, hence a valid (and much tighter) lower bound on the
// true distance. Unreachable product states keep depth 255.
function bfsCombined(depth, nB, moveA, moveB) {
  const n = depth.length;
  depth.fill(255);
  const queue = new Int32Array(n);
  depth[0] = 0;
  queue[0] = 0;
  let qh = 0, qt = 1;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / nB) | 0, b = cur - a * nB;
    const nd = depth[cur] + 1;
    const baseA = a * 18, baseB = b * 18;
    for (let m = 0; m < 18; m++) {
      const nxt = moveA[baseA + m] * nB + moveB[baseB + m];
      if (depth[nxt] === 255) { depth[nxt] = nd; queue[qt++] = nxt; }
    }
  }
  return depth;
}

// Phase-1 lower bound from the combined tables (tighter than the max of
// the three single-coordinate tables).
function p1Bound(tw_, fl_, sl_) {
  const d1 = sliceTwistD[sl_ * 2187 + tw_];
  const d2 = sliceFlipD[sl_ * 2048 + fl_];
  const d3 = twistFlipD[tw_ * 2048 + fl_];
  return d1 > d2 ? (d1 > d3 ? d1 : d3) : (d2 > d3 ? d2 : d3);
}

// Phase-2 lower bound from the combined tables.
function p2Bound(cp_, ep_, sl_) {
  const d1 = cpSlpD[cp_ * 24 + sl_];
  const d2 = epSlpD[ep_ * 24 + sl_];
  return d1 > d2 ? d1 : d2;
}

// BFS over a product coordinate space with 10 moves (phase-2 move set).
function bfsCombined10(depth, nB, moveA, moveB) {
  const n = depth.length;
  depth.fill(255);
  const queue = new Int32Array(n);
  depth[0] = 0;
  queue[0] = 0;
  let qh = 0, qt = 1;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / nB) | 0, b = cur - a * nB;
    const nd = depth[cur] + 1;
    const baseA = a * 10, baseB = b * 10;
    for (let m = 0; m < 10; m++) {
      const nxt = moveA[baseA + m] * nB + moveB[baseB + m];
      if (depth[nxt] === 255) { depth[nxt] = nd; queue[qt++] = nxt; }
    }
  }
  return depth;
}

// ---------------------------------------------------------------- search
// Search state (per cube).
let tw, fl, sl;                 // phase-1 coordinates of the current node
let initTw, initFl, initSl;     // phase-1 coordinates of the initial cube
let initCp, initEp;             // initial corner/edge permutations
let path1, path2;               // move buffers (numbers)
let p2len = 0;                  // length of the phase-2 solution found
let foundDepth = 0;             // phase-1 depth of the successful path
let nodes = 0, nodeLimit = 0, aborted = false;
let enumLimit = 0, enumStopped = false; // soft stop for phase-1 enumeration:
// the enumeration must leave node budget for the phase-2 triage of the
// states it collected, or the collected states are discarded untried.
let g1Visits = 0, dfs2Calls = 0, dfs2Wins = 0;
let totalNodes = 0;

// Replay the first `depth` moves of path1 on the initial cube (corners/edges).
const rCp = new Array(8), rEp = new Array(12);
const rTcp = new Array(8), rTep = new Array(12);
function replayPath1(depth) {
  for (let i = 0; i < 8; i++) rCp[i] = initCp[i];
  for (let i = 0; i < 12; i++) rEp[i] = initEp[i];
  for (let i = 0; i < depth; i++) {
    const mv = BASIC[(path1[i] / 3) | 0];
    const times = (path1[i] % 3) + 1;
    for (let k = 0; k < times; k++) {
      for (let to = 0; to < 8; to++) rTcp[to] = rCp[to];
      for (let to = 0; to < 8; to++) rCp[to] = rTcp[mv.cp[to]];
      for (let to = 0; to < 12; to++) rTep[to] = rEp[to];
      for (let to = 0; to < 12; to++) rEp[to] = rTep[mv.ep[to]];
    }
  }
}

// Phase-2 DFS inside G1. Returns true when solved within maxDepth.
// Nodes used by the current phase-2 search (per G1 state); a state that
// needs more than P2_BUDGET nodes is abandoned, not allowed to eat the cube
// budget that other G1 states could use.
let p2StartNodes = 0;
const P2_BUDGET = 50000;

function dfs2(cp0, ep0, sl0, depth, maxDepth, prevFace) {
  if (cp0 === 0 && ep0 === 0 && sl0 === 0) { p2len = depth; return true; }
  const rem = maxDepth - depth;
  if (rem === 0) return false;
  if (p2Bound(cp0, ep0, sl0) > rem) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (nodes - p2StartNodes > P2_BUDGET) return false; // this state is too costly; move on
  for (let g = 0; g < 10; g++) {
    const f = G1_FACE[g];
    if (f === prevFace) continue;
    if (OPP[f] === prevFace && f < prevFace) continue;
    path2[depth] = g;
    if (dfs2(cpMove[cp0 * 10 + g], epMove[ep0 * 10 + g], slpMove[sl0 * 10 + g], depth + 1, maxDepth, f)) return true;
    if (aborted) return false;
  }
  return false;
}

// Best solution found in the current trySearch (reset per call).
let searchBest = null;
let searchBestLen = Infinity;

// Phase-2 IDA*: find the SHORTEST completion up to maxP2 moves, so each G1
// state contributes its best total. Sets p2len; returns true when found.
// Abandons a state whose search exceeds P2_BUDGET nodes (it is unlikely to
// be the short completion we want, and other G1 states deserve the budget).
function solvePhase2(cp0, ep0, sl0, maxP2) {
  p2StartNodes = nodes;
  const lb = p2Bound(cp0, ep0, sl0);
  for (let p2 = lb; p2 <= maxP2; p2++) {
    if (nodes - p2StartNodes > P2_BUDGET) return false;
    p2len = 0;
    if (dfs2(cp0, ep0, sl0, 0, p2, -1)) return true;
    if (aborted) return false;
  }
  return false;
}

// Phase-1 DFS with a tight depth limit p1lim (an IDA* on the phase-1 depth).
// G1 is only checked at depth == p1lim: shallower G1 states belong to earlier
// (smaller p1lim) iterations, so this keeps each iteration's work disjoint.
// Unlike a first-solution search, this does NOT stop at the first success:
// it records the best total found and keeps enumerating G1 states, so the
// short completions (not just the first one) are found. Returns true only
// when the search must stop (node budget / G1 cap exhausted).
// G1 states collected at the current phase-1 depth, for triage: the
// phase-1 DFS only collects (cp, ep, slice, phase-2 bound, path); the
// phase-2 search then runs on the most promising states first instead of
// in raw enumeration order.
let g1States = [];
let collectFull = false; // collection cap hit: stop enumerating, but triage may still run

function dfs1(depth, totalLimit, p1lim, prevFace) {
  if (depth === p1lim) {
    if (tw === 0 && fl === 0 && sl === 0) {
      g1Visits++;
      replayPath1(depth);
      const c0 = cpIndex(rCp), e0 = epIndex(rEp), s0 = slpIndex(rEp);
      const lb2 = p2Bound(c0, e0, s0);
      // Only a completion strictly better than the best so far can help.
      if (depth + lb2 < searchBestLen) {
        const path = [];
        for (let i = 0; i < depth; i++) path.push(path1[i]);
        g1States.push({ cp: c0, ep: e0, sl: s0, lb: lb2, path });
        if (g1States.length >= COLLECT_CAP) { collectFull = true; return true; }
      }
    }
    return false;
  }
  if (p1Bound(tw, fl, sl) > p1lim - depth) return false;
  if (++nodes > enumLimit) { enumStopped = true; return true; }
  const rem1 = p1lim - depth - 1; // remaining depth after one more move
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (OPP[f] === prevFace && f < prevFace) continue;
    // Save the coordinates (cheaper than re-applying the inverse move).
    const otw = tw, ofl = fl, osl = sl;
    tw = twistMove[tw * 18 + m];
    fl = flipMove[fl * 18 + m];
    sl = sliceMove[sl * 18 + m];
    // Prune in the parent: a child that cannot reach G1 in the remaining
    // depth (bound > rem1) needs no recursive call at all. At rem1 == 0
    // this keeps only G1 states (bound 0), which is exactly the leaf test.
    if (p1Bound(tw, fl, sl) <= rem1) {
      path1[depth] = m;
      if (dfs1(depth + 1, totalLimit, p1lim, f)) return true;
      if (aborted) return true;
    }
    tw = otw; fl = ofl; sl = osl;
  }
  return false;
}

// Budgets (node counts only — never wall clock, for determinism).
const FIRST_T = 21;               // generous total limit while no solution exists yet
const CUBE_BUDGET = 4500000;      // node budget per cube for the whole p1 iteration
const P1_BUDGET = 4500000;        // node budget per phase-1 depth
const COLLECT_CAP = 100000;       // G1 states collected per phase-1 depth
const TRY_CAP = 100000;           // G1 states phase-2 tried per phase-1 depth (all collected; lb skip filters)
const DESPERATE_T = 24, DESPERATE_BUDGET = 5000000;
const GLOBAL_NODE_BUDGET = 34000000; // worst-case wall bound (~35 s at current node rate)

// Solve one cube. Returns a move list, or null when nothing was found.
export function solveCube(cube) {
  initCp = cube.cp.slice();
  initEp = cube.ep.slice();
  initTw = twistOf(cube.co);
  initFl = flipOf(cube.eo);
  initSl = sliceOf(cube.ep);
  path1 = new Array(32);
  path2 = new Array(32);

  // One bounded search for a solution of total length <= totalLimit at
  // phase-1 depth exactly p1cap: enumerate G1 states there and keep the best.
  const trySearch = (totalLimit, p1cap, budget) => {
    tw = initTw; fl = initFl; sl = initSl;
    nodes = 0; nodeLimit = budget; aborted = false; p2len = 0; foundDepth = 0;
    enumLimit = (budget * 0.85) | 0; enumStopped = false;
    g1Visits = 0; dfs2Calls = 0; dfs2Wins = 0;
    searchBest = null; searchBestLen = Infinity;
    g1States = [];
    collectFull = false;
    dfs1(0, totalLimit, p1cap, -1);
    // Triage: try the most promising G1 states first (lowest phase-2 bound).
    g1States.sort((a, b) => (a.lb - b.lb) || (a.cp - b.cp) || (a.ep - b.ep) || (a.sl - b.sl));
    const tries = Math.min(g1States.length, TRY_CAP);
    for (let i = 0; i < tries; i++) {
      if (aborted) break;
      const st = g1States[i];
      const maxP2 = searchBestLen === Infinity ? totalLimit - p1cap : searchBestLen - 1 - p1cap;
      if (maxP2 < st.lb) continue;
      dfs2Calls++;
      for (let j = 0; j < p1cap; j++) path1[j] = st.path[j];
      if (solvePhase2(st.cp, st.ep, st.sl, maxP2)) {
        dfs2Wins++;
        const total = p1cap + p2len;
        if (total < searchBestLen) {
          searchBestLen = total;
          searchBest = [];
          for (let j = 0; j < p1cap; j++) searchBest.push(path1[j]);
          for (let j = 0; j < p2len; j++) searchBest.push(G1[path2[j]]);
        }
      }
    }
    totalNodes += nodes;
    if (DEBUG) console.error(`  trySearch T=${totalLimit} p1cap=${p1cap} budget=${budget} aborted=${aborted} nodes=${nodes} g1=${g1Visits} collected=${g1States.length} tried=${tries} dfs2calls=${dfs2Calls} dfs2wins=${dfs2Wins} len=${searchBest ? searchBest.length : '-'}`);
    return searchBest;
  };

  // Phase-1 depth lower bound; iterate it upward so the search is a tight
  // IDA* that reaches G1 quickly at each depth instead of wandering a loose
  // depth-12 tree. At each depth the G1 states are enumerated and the best
  // total kept, so the best only improves as depths are visited.
  const p1lb = p1Bound(initTw, initFl, initSl);
  const startNodes = totalNodes;
  let best = null;
  for (let p1 = p1lb; p1 <= 13; p1++) {
    if (totalNodes - startNodes >= CUBE_BUDGET) break;
    if (totalNodes > GLOBAL_NODE_BUDGET) break;
    const T = best ? best.length - 1 : FIRST_T;
    if (p1 >= T) break; // even a zero-move phase 2 could not beat the best
    const remaining = Math.min(P1_BUDGET, CUBE_BUDGET - (totalNodes - startNodes));
    const s = trySearch(T, p1, remaining);
    if (s && (!best || s.length < best.length)) best = s;
    if (best && best.length <= 15) break; // near par already; do not burn budget chasing 14
  }
  if (!best) {
    // Desperate fallback (should not happen): generous limits, big budget.
    for (let p1 = p1lb; p1 <= 12 && !best; p1++) {
      if (totalNodes > GLOBAL_NODE_BUDGET) break;
      best = trySearch(DESPERATE_T, p1, DESPERATE_BUDGET);
    }
  }
  return best ? compressMoves(best) : null;
}

// Merge consecutive moves on the same face (quarter-turns add mod 4, so
// R then R2 is one R', and R then R' cancels). Only ever shortens the
// sequence; the result is still verified by replay before it is used.
// Move m = face*3 + pow, pow 0 = CW (+1), 1 = half (+2), 2 = CCW (+3).
export function compressMoves(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (out.length && ((out[out.length - 1] / 3) | 0) === f) {
      const prev = out.pop();
      const sum = ((prev % 3) + 1) + ((m % 3) + 1); // quarter-turns, 1..3 each
      const r = sum % 4;
      if (r === 1) out.push(f * 3 + 0);
      else if (r === 2) out.push(f * 3 + 1);
      else if (r === 3) out.push(f * 3 + 2);
      // r === 0: the two moves cancel entirely
    } else {
      out.push(m);
    }
  }
  return out;
}

// Verify a move list really solves the cube (replay from the facelets).
export function verify(cube, moves) {
  const st = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of moves) applyToCube(st, m);
  return isSolved(st);
}

// ---------------------------------------------------------------- main
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = !!process.env.RUBIK_DEBUG;
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008', 'i009', 'i010'];

const isMain = !!process.argv[1] && process.argv[1].endsWith('main.ts');
if (!isMain) { /* imported for testing */ } else {
buildTables();
if (DEBUG) {
  const mx = (a) => { let m = 0; for (const v of a) if (v > m) m = v; return m; };
  console.error(`tables: twistD max ${mx(twistD)} flipD max ${mx(flipD)} sliceD max ${mx(sliceD)} cpD max ${mx(cpD)} epD max ${mx(epD)} slpD max ${mx(slpD)}`);
}

for (const id of IDS) {
  let moves = [];
  try {
    const s = readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(s);
    if (cube) {
      const before = totalNodes;
      const sol = solveCube(cube);
      if (sol && verify(cube, sol)) moves = sol;
      if (DEBUG) console.error(`${id}: ${moves.length} moves, nodes ${totalNodes - before}, totalNodes ${totalNodes}`);
    } else if (DEBUG) console.error(`${id}: invalid cube string`);
  } catch (e) {
    if (DEBUG) console.error(`${id}: error ${e.message}`);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
if (DEBUG) console.error(`done, totalNodes ${totalNodes}`);
}

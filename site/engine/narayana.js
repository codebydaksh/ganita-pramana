// Narayana Pandita's magic squares (Ganitakaumudi ch. 14).
// 1. Folding method (samputa-vidhi) for samagarbha orders n = 4k: chadya + (flipped) chadaka.
// 2. Turagagati (knight's move) method for 4x4 pandiagonal squares, rules R.1-R.8 on the torus.

export function isMagic(sq, pandiagonal = false) {
  const n = sq.length, M = n * (n * n + 1) / 2;
  const flat = sq.flat();
  if (flat.length !== n * n || [...flat].sort((a, b) => a - b).some((v, i) => v !== i + 1)) return false;
  for (let i = 0; i < n; i++) {
    if (sq[i].reduce((a, b) => a + b, 0) !== M) return false;
    if (sq.reduce((a, r) => a + r[i], 0) !== M) return false;
  }
  const diag = (k, dir) => sq.reduce((a, r, i) => a + r[((dir * i + k) % n + n) % n], 0);
  const ks = pandiagonal ? [...Array(n).keys()] : [0];
  for (const k of ks) if (diag(k, 1) !== M) return false;
  if (pandiagonal) { for (const k of ks) if (diag(k, -1) !== M) return false; }
  else if (diag(n - 1, -1) !== M) return false;
  return true;
}

// Returns { chadya, chadaka, square } for n = 4k.
export function folding(n) {
  if (n % 4 !== 0 || n < 4) throw new Error('folding method here is for samagarbha orders n = 4k');
  const h = n / 2;
  const mt = Array.from({ length: h }, (_, i) => i + 1);          // 1 .. n/2
  const mb = Array.from({ length: h }, (_, i) => n - i);          // n .. n/2+1
  const gt = Array.from({ length: h }, (_, i) => n * i);          // 0, n, ..., n(n/2-1)
  const gb = Array.from({ length: h }, (_, i) => n * (n - 1 - i)); // n(n-1) .. n*n/2
  const chadya = Array.from({ length: n }, (_, r) => {
    const top = r < h, c = top ? h - 1 - r : h - 1 - (r - h);
    return Array.from({ length: n }, (_, j) => ((j % 2 === 0) === top ? mt[c] : mb[c]));
  });
  const chadaka = Array.from({ length: n }, (_, r) => (r % 2 === 0 ? [...gb, ...gt] : [...gt, ...gb]));
  const square = chadya.map((row, r) => row.map((v, j) => v + chadaka[r][j]));
  return { chadya, chadaka, square };
}

// Knight moves on the 4x4 torus: the four distinct displacements.
export const KNIGHT = [[2, 1], [2, 3], [1, 2], [3, 2]];
const addM = (p, m) => [(p[0] + m[0]) % 4, (p[1] + m[1]) % 4];
const negM = (m) => [(4 - m[0]) % 4, (4 - m[1]) % 4];
const key = (p) => p[0] * 4 + p[1];

// start: [row, col] of 1; i1 in 0..3 (move for 2); i2 in 0..2 (move for 3); i5 in 0..1 (move for 5).
// Returns { square, order } where order[v] = [row, col] of v. Throws if a rule cannot be applied.
export function turagagati(start, i1, i2, i5) {
  const pos = {}; const used = new Set();
  const put = (v, p) => { if (used.has(key(p))) throw new Error(`cell taken for ${v}`); pos[v] = p; used.add(key(p)); };
  const m1 = KNIGHT[i1]; const rest = KNIGHT.filter((m) => m !== m1); const m2 = rest[i2];
  const group = (b, a, c) => {
    put(b + 1, addM(pos[b], a)); put(b + 2, addM(pos[b], c));
    const from3 = KNIGHT.map((m) => key(addM(pos[b + 2], m)));
    const cand = KNIGHT.map((m) => addM(pos[b + 1], m)).filter((p) => from3.includes(key(p)) && !used.has(key(p)));
    if (cand.length !== 1) throw new Error(`rule R.4 ambiguous at ${b + 3}`); put(b + 3, cand[0]);
  };
  const pattern = (b) => group(b, used.has(key(addM(pos[b], m1))) ? negM(m1) : m1, used.has(key(addM(pos[b], m2))) ? negM(m2) : m2);
  put(1, start); group(1, m1, m2);
  const left = KNIGHT.filter((m) => m !== m1 && m !== m2);
  put(5, addM(start, left[i5])); pattern(5);
  let free = KNIGHT.map((m) => addM(start, m)).filter((p) => !used.has(key(p)));
  if (free.length !== 1) throw new Error('rule R.7'); put(9, free[0]); pattern(9);
  free = KNIGHT.map((m) => addM(pos[9], m)).filter((p) => !used.has(key(p)));
  if (free.length !== 1) throw new Error('rule R.8'); put(13, free[0]); pattern(13);
  const square = Array.from({ length: 4 }, () => Array(4).fill(0));
  for (const [v, [r, c]] of Object.entries(pos)) square[r][c] = +v;
  return { square, order: pos };
}

export function allTuragagati() {
  const out = [];
  for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++)
    for (let i1 = 0; i1 < 4; i1++) for (let i2 = 0; i2 < 3; i2++) for (let i5 = 0; i5 < 2; i5++)
      out.push({ choice: [r, c, i1, i2, i5], ...turagagati([r, c], i1, i2, i5) });
  return out;
}

// Cow problem (Ganitakaumudi 13.22, example 16). k-fold repeated sum of 1..p = C(p+k, k+1).
const binom = (n, k) => { let c = 1n; for (let i = 0n; i < BigInt(k); i++) c = (c * (BigInt(n) - i)) / (i + 1n); return c; };
export function cowsByRule(years, calfYears = 3) {
  const steps = [];
  for (let k = 1, p = years - calfYears; p > 0; k++, p -= calfYears) steps.push({ k, pada: p, sum: binom(p + k, k + 1) });
  const total = steps.reduce((a, s) => a + s.sum, 0n) + BigInt(years) + 1n;
  return { steps, total };
}
export function cowsByRecurrence(years) {
  const a = [1n, 2n, 3n];
  while (a.length <= years) a.push(a[a.length - 1] + a[a.length - 3]);
  return a.slice(0, years + 1);
}

// Ganitakaumudi 14.41-42 (Dvivedi Part II, pp. 387-388): folding for odd orders (visama).
// The first number of the mula sequence goes in the middle cell of the top row, the sequence runs down
// that column and wraps; every other column is the next cyclic shift (chadya). The guna sequence fills the
// chadaka the same way. Folding = adding the chadaka with its columns reversed (palms together).
export function visamaFolding(mula, guna) {
  const n = mula.length, m = (n - 1) / 2, mod = (x) => ((x % n) + n) % n;
  const chadya = [], chadaka = [], square = [];
  for (let r = 0; r < n; r++) {
    chadya.push([]); chadaka.push([]); square.push([]);
    for (let c = 0; c < n; c++) {
      chadya[r].push(mula[mod(r + c - m)]);
      chadaka[r].push(guna[mod(r + c - m)]);
      square[r].push(mula[mod(r + c - m)] + guna[mod(r - c + m)]);
    }
  }
  return { chadya, chadaka, square };
}

// Line sums of a square: rows, columns, both main diagonals (for squares with a chosen sum).
export function lineSums(sq) {
  const n = sq.length;
  const rows = sq.map((r) => r.reduce((a, b) => a + b, 0));
  const cols = sq[0].map((_, c) => sq.reduce((a, r) => a + r[c], 0));
  const d1 = sq.reduce((a, r, i) => a + r[i], 0), d2 = sq.reduce((a, r, i) => a + r[n - 1 - i], 0);
  return [...rows, ...cols, d1, d2];
}

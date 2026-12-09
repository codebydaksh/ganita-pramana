// Exhaustive count of 4x4 pandiagonal magic squares (no structural assumptions beyond the definition).
const M = 34, rows = [];
for (let a = 1; a <= 16; a++) for (let b = 1; b <= 16; b++) for (let c = 1; c <= 16; c++) {
  const d = M - a - b - c;
  if (d < 1 || d > 16) continue;
  const s = new Set([a, b, c, d]); if (s.size === 4) rows.push([a, b, c, d]);
}
const mask = (r) => r.reduce((m, x) => m | (1 << x), 0);
const R = rows.map((r) => ({ r, m: mask(r) }));
let count = 0; const out = [];
const pan = (q) => { for (let k = 0; k < 4; k++) {
  let s1 = 0, s2 = 0; for (let i = 0; i < 4; i++) { s1 += q[i][(i + k) % 4]; s2 += q[i][(k - i + 4) % 4]; }
  if (s1 !== M || s2 !== M) return false; } return true; };
for (const A of R) for (const B of R) { if (A.m & B.m) continue; const AB = A.m | B.m;
  for (const C of R) { if (C.m & AB) continue;
    const D = [0, 1, 2, 3].map((j) => M - A.r[j] - B.r[j] - C.r[j]);
    if (D.some((x) => x < 1 || x > 16)) continue;
    const dm = mask(D); if (new Set(D).size !== 4 || (dm & (AB | C.m))) continue;
    const q = [A.r, B.r, C.r, D];
    if (pan(q)) { count++; out.push(q.flat().join(',')); } } }
console.log(JSON.stringify({ count }));
import { writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
writeFileSync(join(tmpdir(), 'pan4.txt'), out.sort().join('\n'));

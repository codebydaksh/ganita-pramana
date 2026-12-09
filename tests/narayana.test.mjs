import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { folding, turagagati, allTuragagati, isMagic } from '../site/engine/narayana.js';

test('folding method gives pandiagonal magic squares for n = 4, 8, ..., 24', () => {
  for (let n = 4; n <= 24; n += 4) assert.ok(isMagic(folding(n).square, true), `n=${n}`);
});

test('folding 8x8 equals N1 of arXiv:2108.08915 (typo at row 3, col 6 corrected)', () => {
  assert.deepEqual(folding(8).square[2], [58, 55, 42, 39, 2, 15, 18, 31]);
});

test('knight move rules: 384 choices give 384 distinct pandiagonal squares', () => {
  const all = allTuragagati();
  assert.equal(all.length, 384);
  for (const t of all) assert.ok(isMagic(t.square, true), JSON.stringify(t.choice));
  assert.equal(new Set(all.map((t) => t.square.flat().join(','))).size, 384);
});

test('Narayana is right: there are exactly 384 pandiagonal 4x4 squares, and his rules give all of them', () => {
  // Exhaustive search, independent of Narayana's rules (about 20 seconds).
  const M = 34, rows = [];
  for (let a = 1; a <= 16; a++) for (let b = 1; b <= 16; b++) for (let c = 1; c <= 16; c++) {
    const d = M - a - b - c; if (d < 1 || d > 16) continue;
    if (new Set([a, b, c, d]).size === 4) rows.push([a, b, c, d]);
  }
  const mask = (r) => r.reduce((m, x) => m | (1 << x), 0);
  const R = rows.map((r) => ({ r, m: mask(r) }));
  const found = new Set();
  for (const A of R) for (const B of R) { if (A.m & B.m) continue;
    for (const C of R) { if (C.m & (A.m | B.m)) continue;
      const D = [0, 1, 2, 3].map((j) => M - A.r[j] - B.r[j] - C.r[j]);
      if (D.some((x) => x < 1 || x > 16)) continue;
      const q = [A.r, B.r, C.r, D];
      if (isMagic(q, true)) found.add(q.flat().join(',')); } }
  assert.equal(found.size, 384);
  const gen = new Set(allTuragagati().map((t) => t.square.flat().join(',')));
  assert.deepEqual([...found].sort(), [...gen].sort());
});

test('Lean data matches the engine (T4 and the folding definition outputs)', () => {
  const lean = ['Narayana', 'CowsGeneral', 'Folding'].map((f) => readFileSync(new URL(`../lean/GanitaPramana/${f}.lean`, import.meta.url), 'utf8')).join('\n');
  const t4 = JSON.stringify(turagagati([0, 0], 0, 0, 0).square).replace(/,/g, ', ').replace(/\], \[/g, '], [');
  assert.ok(lean.replace(/\s+/g, ' ').includes(`def T4 : List (List Nat) := ${t4}`), t4);
  const n1 = lean.match(/def N1 : List \(List Nat\) :=([\s\S]*?)\n\n/)[1].replace(/\s+/g, '');
  assert.equal(n1, JSON.stringify(folding(8).square));
});

test('every theorem named on the page exists in the Lean files', () => {
  const lean = ['Narayana', 'CowsGeneral', 'Folding', 'Pandiagonal384'].map((f) => readFileSync(new URL(`../lean/GanitaPramana/${f}.lean`, import.meta.url), 'utf8')).join('\n');
  const page = readFileSync(new URL('../site/narayana/index.html', import.meta.url), 'utf8');
  const names = [...page.matchAll(/<code>([A-Za-z0-9_]+)<\/code>/g)].map((m) => m[1]).filter((n) => n !== 'sorry');
  assert.ok(names.length >= 4);
  for (const n of names) assert.match(lean, new RegExp(`theorem ${n}\\b`), n);
});

import { cowsByRule, cowsByRecurrence } from '../site/engine/narayana.js';
test('cow rule (13.22) gives 2745 for 20 years and equals the recurrence for n < 200', () => {
  assert.equal(cowsByRule(20, 3).total, 2745n);
  const rec = cowsByRecurrence(199);
  for (let n = 0; n < 200; n++) assert.equal(cowsByRule(n, 3).total, rec[n], `n=${n}`);
});
test('the Lean cowsRule formula, mirrored in JS, equals the engine for n < 40', () => {
  const binom = (n, k) => { let c = 1n; for (let i = 0n; i < BigInt(k); i++) c = (c * (BigInt(n) - i)) / (i + 1n); return c; };
  const leanRule = (years, t) => { let s = 0n; for (let k = 1; k <= years; k++) if (t * k < years) s += binom(years - t * k + k, k + 1); return 1n + BigInt(years) + s; };
  for (let n = 0; n < 40; n++) assert.equal(leanRule(n, 3), cowsByRule(n, 3).total);
});

// Ganitakaumudi Part II p. 375: the printed 4x4 example with chosen sum 40 (mula 1..4, guna 0,5,10,15).
test('printed folding example (p. 375): chadya + mirrored chadaka, pandiagonal with sum 40', () => {
  const chadya = [[2, 3, 2, 3], [1, 4, 1, 4], [3, 2, 3, 2], [4, 1, 4, 1]];
  const chadaka = [[5, 0, 10, 15], [10, 15, 5, 0], [5, 0, 10, 15], [10, 15, 5, 0]];
  const printed = [[17, 13, 2, 8], [1, 9, 16, 14], [18, 12, 3, 7], [4, 6, 19, 11]];
  const folded = chadya.map((row, r) => row.map((v, j) => v + chadaka[r][3 - j]));
  assert.deepEqual(folded, printed);
  const n = 4, S = 40;
  for (let i = 0; i < n; i++) {
    assert.equal(printed[i].reduce((a, b) => a + b, 0), S);
    assert.equal(printed.reduce((a, r) => a + r[i], 0), S);
    let d1 = 0, d2 = 0;
    for (let r = 0; r < n; r++) { d1 += printed[r][(r + i) % n]; d2 += printed[r][(i - r + n) % n]; }
    assert.equal(d1, S); assert.equal(d2, S);
  }
  assert.equal(new Set(printed.flat()).size, 16);
});

import { visamaFolding, lineSums } from '../site/engine/narayana.js';

test('odd-order folding 14.41-42: printed 3x3 example, sum 24 (p. 388-389)', () => {
  const { chadya, chadaka, square } = visamaFolding([1, 2, 3], [0, 6, 12]);
  assert.deepEqual(chadya, [[3, 1, 2], [1, 2, 3], [2, 3, 1]]);
  assert.deepEqual(chadaka, [[12, 0, 6], [0, 6, 12], [6, 12, 0]]);
  assert.deepEqual(square, [[9, 1, 14], [13, 8, 3], [2, 15, 7]]);
  assert.ok(lineSums(square).every((s) => s === 24));
});

test('odd-order folding: printed 5x5 example, sum 90 (p. 389)', () => {
  const { chadya, chadaka, square } = visamaFolding([1, 2, 3, 4, 5], [5, 10, 15, 20, 25]);
  assert.deepEqual(chadya[0], [4, 5, 1, 2, 3]);
  assert.deepEqual(chadaka[0], [20, 25, 5, 10, 15]);
  assert.ok(lineSums(square).every((s) => s === 90));
  assert.equal(new Set(square.flat()).size, 25);
});

test('odd-order folding: 7x7 example, sum 238 (gajaramahasta, p. 388; IJHS 47.4 Fig. 6)', () => {
  const g = [0, 10, 20, 30, 40, 50, 60];
  const { chadya, chadaka, square } = visamaFolding([1, 2, 3, 4, 5, 6, 7], g);
  assert.deepEqual(chadya[0], [5, 6, 7, 1, 2, 3, 4]);
  assert.deepEqual(chadaka[0], [40, 50, 60, 0, 10, 20, 30]);
  assert.ok(lineSums(square).every((s) => s === 238));
});

test('odd-order folding gives a normal magic square for every odd n from 3 to 25', () => {
  for (let n = 3; n <= 25; n += 2) {
    const mula = [...Array(n).keys()].map((i) => i + 1), guna = mula.map((v) => (v - 1) * n);
    assert.ok(isMagic(visamaFolding(mula, guna).square), String(n));
  }
});

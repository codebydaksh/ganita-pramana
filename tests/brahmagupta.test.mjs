import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { add, sub, mul, div, fromInt, toInt, show, leanConvention } from '../site/engine/brahmagupta.js';

const R = 40;
test('18.30 addition rules give integer addition', () => {
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) assert.equal(toInt(add(fromInt(a), fromInt(b)).result), a + b);
});
test('18.31-32 subtraction rules give integer subtraction', () => {
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) assert.equal(toInt(sub(fromInt(a), fromInt(b)).result), a - b);
});
test('18.33 multiplication rules give integer multiplication', () => {
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) assert.equal(toInt(mul(fromInt(a), fromInt(b)).result), a * b + 0); // + 0 turns JavaScript's -0 into 0
});
test('18.34 division of non-zeros: sign and value agree with ordinary division', () => {
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) {
    if (a === 0 || b === 0) continue;
    const r = div(fromInt(a), fromInt(b)).result;
    const v = (r.s === 'rna' ? -1 : 1) * r.p / r.q;
    assert.ok(Math.abs(v - a / b) < 1e-12);
    assert.equal(show(r), leanConvention('div', a, b));
  }
});
test('18.34: zero divided by zero is zero, and Lean agrees', () => {
  assert.equal(show(div(fromInt(0), fromInt(0)).result), '0');
  assert.equal(leanConvention('div', 0, 0), '0');
});
test('18.35: a non-zero divided by zero is a taccheda; Lean gives 0 instead', () => {
  const r = div(fromInt(5), fromInt(0));
  assert.equal(r.verse, '18.35');
  assert.equal(show(r.result), '5/0');
  assert.equal(leanConvention('div', 5, 0), '0');
});
test('every theorem named on the page exists in the Lean file', () => {
  const lean = readFileSync(new URL('../lean/GanitaPramana/Brahmagupta.lean', import.meta.url), 'utf8');
  const page = readFileSync(new URL('../site/brahmagupta/index.html', import.meta.url), 'utf8');
  const names = [...page.matchAll(/<code>([a-z_]+)<\/code>/g)].map((m) => m[1]);
  assert.ok(names.length >= 5);
  for (const n of names) assert.match(lean, new RegExp(`theorem ${n}\\b`), n);
});

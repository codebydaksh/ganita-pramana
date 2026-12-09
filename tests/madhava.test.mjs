import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { piEstimate, correctDecimals, toDecimal, leibniz, CORRECTIONS } from '../site/engine/madhava.js';

const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const eq = (a, b) => a[0] * b[1] === b[0] * a[1];
const sub = (a, b) => [a[0] * b[1] - b[0] * a[1], a[1] * b[1]];

// Mirrors the Lean theorems step_F1, step_F2, step_F3 with exact BigInt rationals.
test('step identities for F1, F2, F3 (same statements as the Lean file)', () => {
  for (let k = 1n; k <= 300n; k++) {
    const p = 2n * k + 1n;
    const d = (F) => sub(sub([1n, p], F(k)), F(k + 1n));
    assert.ok(eq(d(CORRECTIONS.F1), [-1n, p ** 3n - p]));
    assert.ok(eq(d(CORRECTIONS.F2), [4n, p ** 5n + 4n * p]));
    const x = d(CORRECTIONS.F3);
    assert.ok(eq([x[0] * (p ** 7n + 7n * p ** 5n + 28n * p ** 3n - 36n * p), x[1]], [-36n, 1n]));
  }
});

test('S(3) = 13/15', () => { assert.ok(eq(leibniz(3), [13n, 15n])); });

test('third correction after 31 terms gives pi to 10 decimals', () => {
  assert.ok(correctDecimals(piEstimate(31, 'F3')) >= 10);
  assert.ok(toDecimal(piEstimate(31, 'F3'), 10).startsWith('3.1415926535'));
});

test('each correction beats the one before it at n = 20', () => {
  const d = ['none', 'F1', 'F2', 'F3'].map((w) => correctDecimals(piEstimate(20, w)));
  for (let i = 1; i < d.length; i++) assert.ok(d[i] > d[i - 1], d.join(','));
});

test('every theorem named on the page exists in the Lean file', () => {
  const lean = readFileSync(new URL('../lean/GanitaPramana/Madhava.lean', import.meta.url), 'utf8');
  const page = readFileSync(new URL('../site/madhava/index.html', import.meta.url), 'utf8');
  const names = [...page.matchAll(/<code>([A-Za-z0-9_]+)<\/code>/g)].map((m) => m[1]);
  assert.ok(names.length >= 4);
  for (const n of names) assert.match(lean, new RegExp(`theorem ${n}\\b`), n);
});

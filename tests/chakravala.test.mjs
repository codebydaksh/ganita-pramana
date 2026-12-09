import { test } from 'node:test';
import assert from 'node:assert/strict';
import { chakravala, fundamental } from '../site/engine/chakravala.js';

test("Bhaskara's examples: n = 61 and n = 67", () => {
  const r61 = chakravala(61); assert.equal(r61.a, 1766319049n); assert.equal(r61.b, 226153980n);
  const r67 = chakravala(67); assert.equal(r67.a, 48842n); assert.equal(r67.b, 5967n);
});

test('every step keeps a^2 - n b^2 = k, and the end is a solution (n < 1000)', () => {
  for (let n = 2; n < 1000; n++) {
    if (Number.isInteger(Math.sqrt(n))) continue;
    const { a, b, steps } = chakravala(n);
    for (const s of steps) assert.equal(s.a * s.a - BigInt(n) * s.b * s.b, s.k);
    assert.equal(a * a - BigInt(n) * b * b, 1n);
  }
});

test('the two-sided rule returns the least solution for every non-square n < 3000, both tie-breaks (evidence, not proof)', () => {
  for (let n = 2; n < 3000; n++) {
    if (Number.isInteger(Math.sqrt(n))) continue;
    const f = fundamental(n);
    for (const tie of ['smaller', 'larger']) { const r = chakravala(n, { tie }); assert.equal(r.a, f.a, `${n} ${tie}`); assert.equal(r.b, f.b); }
  }
});

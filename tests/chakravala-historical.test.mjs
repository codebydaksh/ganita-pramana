// Tests for the JavaScript reconstruction of the historical Chakravala comparison.
// The Lean-verified facts used as oracles are cited per test. Everything else is a numerical check of the
// JavaScript implementation, not a proof.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {
  isqrt, parseN, chooseMultiplier, chooseLeanWindow, rawRun, rawStep, shortcutValue, historical, ordinary,
  continuedFraction, compare, ELIGIBLE, isEligible, rawTransitions,
} from '../site/engine/chakravala-historical.js';
import { chakravala, fundamental } from '../site/engine/chakravala.js';

const nonSquares = (lo, hi) => { const out = []; for (let n = lo; n <= hi; n++) if (!Number.isInteger(Math.sqrt(n))) out.push(n); return out; };

test('Lean-verified universal counts and pairs (ChakravalaTieIndep.univ_5/13/21/61, docs table)', () => {
  const table = [
    [5, 1, 2, 9n, 4n], [13, 3, 6, 649n, 180n], [21, 1, 4, 55n, 12n], [61, 2, 14, 1766319049n, 226153980n],
  ];
  for (const [n, U, T, x, y] of table) {
    for (const tie of ['smaller', 'larger']) {
      const c = compare(n, { tie });
      assert.equal(c.U, U, `U for n=${n}`); assert.equal(c.T, T, `T for n=${n}`);
      assert.equal(c.historical.x, x); assert.equal(c.historical.y, y);
      assert.equal(c.ordinary.x, x); assert.equal(c.ordinary.y, y);
      assert.equal(c.savings, T - U);
    }
  }
});

test('continued-fraction stage counts for 5, 13, 21, 61 are 2, 10, 6, 22 (numerical, not kernel-checked examples)', () => {
  assert.deepEqual([5, 13, 21, 61].map((n) => continuedFraction(n).I), [2, 10, 6, 22]);
  assert.equal(continuedFraction(61).period, 11);
});

test('invalid inputs are rejected (mirrors solve_none_small, solve_none_square)', () => {
  for (const bad of [0, 1, -5, 4, 9, 144, 0n, 1n, -7n, 10n ** 20n, '49', '1.5', 'abc', '', 1.5, NaN, Infinity, 2 ** 60, null, undefined]) {
    assert.equal(parseN(bad).ok, false, `accepted ${String(bad)}`);
  }
  for (const fn of [historical, ordinary, continuedFraction, compare]) {
    assert.throws(() => fn(1)); assert.throws(() => fn(16)); assert.throws(() => fn(-3)); assert.throws(() => fn('x'));
  }
  assert.equal(parseN('  61 ').n, 61n);
  assert.equal(parseN(2n ** 61n).ok, true); // 2^61 is not a square
});

test('isqrt is exact far beyond 2^53', () => {
  for (const v of [0n, 1n, 2n, 3n, 4n, 99n, 10n ** 30n, 10n ** 30n - 1n, 2n ** 128n + 1n, (2n ** 70n + 3n) ** 2n]) {
    const r = isqrt(v); assert.ok(r * r <= v && (r + 1n) * (r + 1n) > v, String(v));
  }
});

test('fast chooser equals the Lean window chooser and satisfies BestIn at every state (n <= 600, numerical)', () => {
  for (const n of nonSquares(2, 600)) {
    const N = BigInt(n);
    for (const s of rawRun(n).states.slice(1, -1)) {
      const c = chooseMultiplier(N, s, 'smaller');
      assert.equal(c.m, chooseLeanWindow(N, s), `n=${n}`);
      // BestIn: m > 0, k | a + b m, and |m^2 - n| least among positive admissible x (checked in a wide window)
      assert.ok(c.m > 0n && (s.a + s.b * c.m) % s.k === 0n);
      const K = s.k < 0n ? -s.k : s.k, d = (x) => { const v = x * x - N; return v < 0n ? -v : v; };
      for (let x = 1n; x <= isqrt(N) + 3n * K + 3n; x++) if ((s.a + s.b * x) % K === 0n) assert.ok(d(c.m) <= d(x));
    }
  }
});

test('every raw division is exact and every state keeps a^2 - n b^2 = k (n <= 1000)', () => {
  for (const n of nonSquares(2, 1000)) {
    const N = BigInt(n), { states } = rawRun(n, { tie: n % 2 ? 'smaller' : 'larger' });
    assert.deepEqual(states[0], { t: 0, a: 1n, b: 0n, k: 1n, m: null, choice: null });
    for (const s of states) assert.equal(s.a * s.a - N * s.b * s.b, s.k);
    for (let t = 1; t < states.length; t++) {
      const p = states[t - 1], m = states[t].m;
      for (const num of [p.a * m + N * p.b, p.a + p.b * m, m * m - N]) assert.equal(num % p.k, 0n);
    }
  }
  // (8, 1, 3) is a valid state for n = 61 (64 − 61 = 3). m = 7 is admissible (all three divisions exact);
  // m = 6 is not: 8·6 + 61·1 = 109 is not divisible by 3, so the step must refuse it.
  assert.deepEqual(rawStep(61n, 7n, { a: 8n, b: 1n, k: 3n }), { a: 39n, b: 5n, k: -4n });
  assert.throws(() => rawStep(61n, 6n, { a: 8n, b: 1n, k: 3n }), /inexact/);
});

test('first-eligible stopping: U is the first t >= 1 with k in {±1, ±2, ±4}; U <= T; strict iff k_U != 1', () => {
  for (const n of nonSquares(2, 1500)) {
    const c = compare(n), st = c.ordinary.states;
    assert.ok(isEligible(st[c.U].k));
    for (let t = 1; t < c.U; t++) assert.ok(!isEligible(st[t].k), `n=${n} t=${t}`);
    assert.equal(st[c.T].k, 1n);
    for (let t = 1; t < c.T; t++) assert.notEqual(st[t].k, 1n);
    assert.ok(c.U <= c.T);
    assert.equal(c.U < c.T, st[c.U].k !== 1n); // ChakravalaHistorical.historical_run
    assert.deepEqual(c.historical.states.map((s) => s.k), st.slice(0, c.U + 1).map((s) => s.k));
  }
});

test('all six signed eligible norms and both parity branches of norm four occur, each giving the fundamental pair', () => {
  const seen = new Map();
  for (const n of nonSquares(2, 200)) {
    const h = historical(n);
    if (!seen.has(h.branch)) seen.set(h.branch, n);
    const f = fundamental(n);
    assert.equal(h.x, f.a, `n=${n}`); assert.equal(h.y, f.b, `n=${n}`);
  }
  assert.deepEqual([...seen.keys()].sort(), [
    'k = +1', 'k = +2', 'k = +4, A even', 'k = +4, A odd', 'k = −1', 'k = −2', 'k = −4, A even', 'k = −4, A odd',
  ].sort());
  // first small witnesses (numerical observation from this implementation)
  assert.deepEqual(Object.fromEntries(seen), {
    'k = −1': 2, 'k = +1': 3, 'k = −2': 6, 'k = +2': 7, 'k = −4, A even': 20, 'k = +4, A odd': 21,
    'k = +4, A even': 28, 'k = −4, A odd': 29,
  });
  const signed = new Set([...seen.values()].map((n) => historical(n).state.k));
  assert.deepEqual([...signed].sort((a, b) => Number(a - b)), [...ELIGIBLE].sort((a, b) => Number(a - b)));
});

test('shortcut branches on explicit states, exact integer results', () => {
  // n = 21, U = 1: (5, 1, 4), A odd -> cube (A(A²−3)/2, B(A²−1)/2) = (55, 12)
  let v = shortcutValue(21n, { a: 5n, b: 1n, k: 4n });
  assert.equal(v.branch, 'k = +4, A odd'); assert.deepEqual([v.x, v.y], [55n, 12n]);
  // n = 61, U = 2: (39, 5, -4), A odd -> cube then square
  const h61 = historical(61);
  assert.deepEqual([h61.state.a < 0n ? -h61.state.a : h61.state.a, h61.state.b < 0n ? -h61.state.b : h61.state.b, h61.state.k], [39n, 5n, -4n]);
  v = shortcutValue(61n, h61.state);
  assert.equal(v.branch, 'k = −4, A odd');
  assert.deepEqual([v.steps[0].x, v.steps[0].y, v.steps[0].norm], [29718n, 3805n, -1n]);
  assert.deepEqual([v.x, v.y], [1766319049n, 226153980n]);
  // signs of a, b do not matter (natAbs in shortcutValue)
  const w = shortcutValue(61n, { a: -39n, b: -5n, k: -4n });
  assert.deepEqual([w.x, w.y], [v.x, v.y]);
  // k = −1 squares, k = ±2 squares and halves, even k = ±4 squares and quarters
  assert.deepEqual(Object.values(shortcutValue(5n, { a: 2n, b: 1n, k: -1n })).slice(0, 2), [9n, 4n]);
  assert.deepEqual(Object.values(shortcutValue(7n, { a: 3n, b: 1n, k: 2n })).slice(0, 2), [8n, 3n]);
  assert.deepEqual(Object.values(shortcutValue(6n, { a: 2n, b: 1n, k: -2n })).slice(0, 2), [5n, 2n]);
  assert.deepEqual(Object.values(shortcutValue(20n, { a: 4n, b: 1n, k: -4n })).slice(0, 2), [9n, 2n]);
  const h28 = historical(28); assert.equal(h28.branch, 'k = +4, A even'); assert.deepEqual([h28.x, h28.y], [127n, 24n]);
});

test('a norm-four shortcut applied at a LATER state need not be fundamental (why first-eligible matters)', () => {
  // n = 21: the raw run meets k = +4 again at t = 3; the cube there gives 6049, not the fundamental 55.
  const st = ordinary(21).states;
  assert.equal(st[3].k, 4n);
  const late = shortcutValue(21n, st[3]);
  assert.equal(late.x * late.x - 21n * late.y * late.y, 1n); // still a solution ...
  assert.notEqual(late.x, 55n); // ... but not the fundamental one
  assert.equal(late.x, 6049n);
});

test('historical, ordinary and continued fractions agree; tie-break never changes U, T or the pair (n <= 1500)', () => {
  let ties = 0;
  for (const n of nonSquares(2, 1500)) {
    const a = compare(n, { tie: 'smaller' }), b = compare(n, { tie: 'larger' });
    assert.ok(a.agree && b.agree, `n=${n}`);
    assert.equal(a.pellHistorical, 1n); assert.equal(a.pellOrdinary, 1n); assert.equal(a.pellCF, 1n);
    assert.equal(a.U, b.U); assert.equal(a.T, b.T); assert.equal(a.historical.x, b.historical.x);
    assert.deepEqual(a.ordinary.states.map((s) => (s.k < 0n ? -s.k : s.k)), b.ordinary.states.map((s) => (s.k < 0n ? -s.k : s.k)));
    // ChakravalaSteps.run_count: T <= I <= 2T
    assert.ok(a.T <= a.I && a.I <= 2 * a.T, `n=${n}`);
    ties += a.ties;
  }
  assert.ok(ties > 0, 'the range should exercise genuine ties');
});

test('agreement with the existing ordinary engine: T = existing step count + 1 (n < 1000)', () => {
  for (const n of nonSquares(2, 999)) {
    const old = chakravala(n), o = ordinary(n);
    assert.equal(o.T, old.steps.length, `n=${n}`); // existing table starts at time 1
    assert.equal(o.x, old.a); assert.equal(o.y, old.b);
    assert.deepEqual(o.states.slice(1).map((s) => (s.k < 0n ? -s.k : s.k)), old.steps.map((s) => (s.k < 0n ? -s.k : s.k)));
  }
});

test('large integers: exact BigInt results, no Number conversion', () => {
  const c991 = compare(991);
  assert.equal(c991.historical.x, 379516400906811930638014896080n);
  assert.equal(c991.historical.y, 12055735790331359447442538767n);
  assert.equal(typeof c991.historical.x, 'bigint');
  // Large n with short continued-fraction periods (m^2 + 1, m^2 + 2, m^2 - 1), so the test stays bounded.
  const m = 10n ** 20n;
  const known = [[m * m + 1n, 2n * m * m + 1n, 2n * m], [m * m + 2n, m * m + 1n, m], [m * m - 1n, m, 1n]];
  for (const [n, x, y] of known) {
    const c = compare(n);
    assert.ok(c.agree, String(n)); assert.equal(c.pellHistorical, 1n);
    assert.equal(c.historical.x, x); assert.equal(c.historical.y, y);
  }
  assert.equal(compare(String(m * m + 1n)).historical.x, 2n * m * m + 1n); // string input, n = 10^40 + 1
  const c = compare(9999991); // moderate n beyond the old page's typical examples
  assert.ok(c.agree); assert.ok(c.historical.x > BigInt(Number.MAX_SAFE_INTEGER));
});

// ---- R3: genuine early termination, limit semantics, input checking of shortcutValue ----

test('historical() stops at U itself: it succeeds with a transition budget of exactly U, ordinary() does not', () => {
  const h61 = historical(61, { maxTransitions: 2 });
  assert.equal(h61.U, 2); assert.deepEqual([h61.x, h61.y], [1766319049n, 226153980n]);
  assert.equal(h61.states.length, 3); // states 0, 1, 2 only: nothing beyond U was computed
  assert.throws(() => ordinary(61, { maxTransitions: 2 }), /practical transition limit 2/);
  const h5 = historical(5, { maxTransitions: 1 });
  assert.equal(h5.U, 1); assert.deepEqual([h5.x, h5.y], [9n, 4n]);
  assert.throws(() => ordinary(5, { maxTransitions: 1 }), /practical transition limit 1/);
  // n = 13: U = 3, T = 6
  assert.deepEqual([historical(13, { maxTransitions: 3 }).x, historical(13, { maxTransitions: 3 }).y], [649n, 180n]);
  assert.throws(() => ordinary(13, { maxTransitions: 5 }), /limit 5/);
});

test('transition-limit boundaries: a run needing t transitions succeeds with limit t and fails with t - 1', () => {
  for (const [n, U, T] of [[5, 1, 2], [13, 3, 6], [21, 1, 4], [61, 2, 14]]) {
    assert.equal(historical(n, { maxTransitions: U }).U, U);
    assert.equal(ordinary(n, { maxTransitions: T }).T, T);
    if (U > 1) assert.throws(() => historical(n, { maxTransitions: U - 1 }), /practical transition limit/);
    assert.throws(() => ordinary(n, { maxTransitions: T - 1 }), /practical transition limit/);
  }
  // the generator itself performs no transition before the consumer asks for one
  const g = rawTransitions(61n, { maxTransitions: 1 });
  assert.deepEqual(g.next().value, { t: 0, a: 1n, b: 0n, k: 1n, m: null, choice: null });
  assert.equal(g.next().value.t, 1);
  assert.throws(() => g.next(), /practical transition limit 1/);
});

test('invalid transition limits and tie policies are rejected explicitly', () => {
  for (const bad of [0, -1, 1.5, NaN, Infinity, '2', 2n, null, 2 ** 60]) {
    assert.throws(() => historical(61, { maxTransitions: bad }), RangeError, String(bad));
    assert.throws(() => ordinary(61, { maxTransitions: bad }), RangeError, String(bad));
  }
  assert.throws(() => historical(61, { tie: 'random' }), RangeError);
});

test('historical() and ordinary() agree with the prefix relation without depending on each other (n <= 400)', () => {
  for (const n of nonSquares(2, 400)) {
    const h = historical(n), o = ordinary(n);
    assert.deepEqual(h.states, o.states.slice(0, h.U + 1));
    assert.equal(h.U, o.states.findIndex((s, t) => t >= 1 && isEligible(s.k)));
  }
});

test('shortcutValue rejects non-eligible norms, invalid states and non-BigInt input', () => {
  assert.throws(() => shortcutValue(61n, { a: 8n, b: 1n, k: 3n }), /not an eligible norm/);
  assert.throws(() => shortcutValue(28n, { a: 6n, b: 1n, k: 8n }), /not an eligible norm/);
  assert.throws(() => shortcutValue(61n, { a: 39n, b: 5n, k: 4n }), /does not satisfy/); // 1521 - 1525 = -4, not 4
  assert.throws(() => shortcutValue(61, { a: 39n, b: 5n, k: -4n }), TypeError);
  assert.throws(() => shortcutValue(61n, { a: 39, b: 5, k: -4 }), TypeError);
});

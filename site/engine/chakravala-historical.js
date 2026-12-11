// Historical Chakravala with composition shortcuts, ordinary two-sided cyclic Chakravala, and continued fractions,
// side by side, in exact BigInt arithmetic.
//
// Status: a JavaScript reconstruction of the Lean definitions, tested against the Lean-verified results.
// This file is NOT itself formally verified. Lean references (namespace GanitaPramana):
//   Chakravala.step, Chakravala.choose, Chakravala.startState      (lean/GanitaPramana/Chakravala.lean)
//   ChakravalaProgram.rawRun, rawM                                  (raw run from (1, 0, 1), signed)
//   ChakravalaLink.BestIn, ChakravalaRuns.Admissible                (admissible best-choice runs, any tie-break)
//   ChakravalaHistorical.Eligible, shortcutValue                    (k in {±1, ±2, ±4}; composition branches)
//   ChakravalaHistoricalAlg.histScan, ChakravalaFuel.historicalSolve, histFuel = 2 n^3 + 1
//   ChakravalaSteps.run_count                                       (I = T + S, stage indexing)
//
// Conventions (docs/historical-chakravala.md): time 0 is (1, 0, 1); time 1 is (a0, 1, a0^2 - n) with a0 the
// positive integer minimizing |a0^2 - n|; every later transition is the signed raw step
//   (a, b, k) -> ((a m + n b) / k, (a + b m) / k, (m^2 - n) / k)
// with m > 0, k | a + b m and |m^2 - n| least. U is the first time t >= 1 with k in {±1, ±2, ±4}; T is the first
// time t >= 1 with k = +1. Both include initialization and exclude composition operations. I is the first
// continued-fraction stage i >= 1 at which p_{i-1}^2 - n q_{i-1}^2 = +1 (a different counting unit).
// The shortcut is applied ONLY at the first eligible state U. Applying a norm-four shortcut at a later state is
// not covered by the Lean theorem and need not give the fundamental solution.

const abs = (x) => (x < 0n ? -x : x);

/** Exact integer square root of a nonnegative BigInt (Newton iteration; no Number conversion). */
export function isqrt(n) {
  if (typeof n !== 'bigint') throw new TypeError('isqrt expects a BigInt');
  if (n < 0n) throw new RangeError('isqrt of a negative number');
  if (n < 2n) return n;
  let x = 1n << (BigInt(n.toString(2).length + 1) >> 1n);
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) break;
    x = y;
  }
  while (x * x > n) x--;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x;
}

/** Exact division; throws if the remainder is not zero (would indicate an implementation error). */
function exactDiv(num, den, what) {
  if (den === 0n) throw new Error(`division by zero in ${what}`);
  if (num % den !== 0n) throw new Error(`inexact division in ${what}: ${num} / ${den}`);
  return num / den;
}

/**
 * Parse and validate n. Accepts a BigInt, a safe-integer Number, or a string of decimal digits.
 * Valid input (matching ChakravalaFuel.historicalSolve): n > 1 and n not a perfect square.
 * Returns { ok: true, n } or { ok: false, reason, n? }. Never converts large values to Number.
 */
export function parseN(input) {
  let n;
  if (typeof input === 'bigint') n = input;
  else if (typeof input === 'number') {
    if (!Number.isSafeInteger(input)) return { ok: false, reason: 'not a safe whole number (use a string or BigInt for large n)' };
    n = BigInt(input);
  } else if (typeof input === 'string') {
    const s = input.trim();
    if (!/^[+-]?\d+$/.test(s)) return { ok: false, reason: 'not a whole number' };
    n = BigInt(s);
  } else return { ok: false, reason: 'unsupported input type' };
  if (n <= 1n) return { ok: false, n, reason: 'n must be greater than 1' };
  const r = isqrt(n);
  if (r * r === n) return { ok: false, n, reason: `n = ${r}² is a perfect square; x² − n·y² = 1 has no solution with y > 0` };
  return { ok: true, n };
}

function requireValid(input) {
  const p = parseN(input);
  if (!p.ok) throw new RangeError(`invalid n: ${p.reason}`);
  return p.n;
}

/** Modular inverse of b modulo K (K >= 1), assuming gcd(b, K) = 1. */
function modInv(b, K) {
  if (K === 1n) return 0n;
  let [r0, r1] = [((b % K) + K) % K, K];
  let [s0, s1] = [1n, 0n];
  while (r1 !== 0n) {
    const q = r0 / r1;
    [r0, r1] = [r1, r0 - q * r1];
    [s0, s1] = [s1, s0 - q * s1];
  }
  if (r0 !== 1n) throw new Error('b is not invertible modulo |k' + '|');
  return ((s0 % K) + K) % K;
}

/**
 * The admissible multipliers at state (a, b, k): positive m with k | a + b m form one residue class mod |k|
 * (ChakravalaLink.class_iff, using gcd(b, k) = 1). The least |m^2 - n| on that class is attained by the largest
 * class member <= floor(sqrt n) or the smallest one > floor(sqrt n). Returns the chosen m together with the
 * evidence shown on the page.
 *   tie = 'smaller' reproduces Chakravala.choose (first least value in ascending order).
 *   tie = 'larger'  is another admissible best choice (ChakravalaRuns.Admissible allows any tie-break).
 */
export function chooseMultiplier(n, s, tie = 'smaller') {
  const K = abs(s.k);
  const r = isqrt(n);
  const residue = K === 1n ? 0n : (((-s.a * modInv(s.b, K)) % K) + K) % K; // m ≡ residue (mod K)
  let below = r - (((r - residue) % K) + K) % K; // largest class member <= r
  const above = below + K; // smallest class member > r
  const cands = [];
  if (below > 0n) cands.push(below);
  cands.push(above);
  const dist = (m) => abs(m * m - n);
  let best = cands[0];
  for (const m of cands.slice(1)) if (dist(m) < dist(best)) best = m;
  const ties = cands.filter((m) => dist(m) === dist(best));
  const m = tie === 'larger' ? ties[ties.length - 1] : ties[0];
  if ((s.a + s.b * m) % K !== 0n) throw new Error('admissibility check failed');
  return {
    m, K, residue, candidates: cands.map((c) => ({ m: c, dist: dist(c) })), tie: ties.length > 1,
  };
}

/** Reference chooser written exactly like Lean's Chakravala.choose (window scan); used by the tests. */
export function chooseLeanWindow(n, s) {
  const K = abs(s.k), r = isqrt(n);
  let best = null;
  for (let i = 0n; i < 4n * K + 6n; i++) {
    const m = r - 2n * K - 2n + i;
    if (!(m > 0n && (s.a + s.b * m) % K === 0n)) continue;
    if (best === null || abs(m * m - n) < abs(best * best - n)) best = m;
  }
  return best === null ? 1n : best;
}

/** Signed raw step (Chakravala.step) with exactness checks. */
export function rawStep(n, m, s) {
  return {
    a: exactDiv(s.a * m + n * s.b, s.k, 'a-update'),
    b: exactDiv(s.a + s.b * m, s.k, 'b-update'),
    k: exactDiv(m * m - n, s.k, 'k-update'),
  };
}

export const ELIGIBLE = [1n, -1n, 2n, -2n, 4n, -4n];
export const isEligible = (k) => ELIGIBLE.includes(k);

/** a0: positive integer minimizing |a0^2 - n| (Chakravala.startState). */
export function a0(n) {
  const r = isqrt(n);
  return n - r * r <= (r + 1n) * (r + 1n) - n ? r : r + 1n;
}

export const DEFAULT_MAX_TRANSITIONS = 1_000_000;

/** A practical transition limit must be a safe integer >= 1 (it is not a mathematical bound). */
function checkLimit(maxTransitions) {
  if (!Number.isSafeInteger(maxTransitions) || maxTransitions < 1) {
    throw new RangeError(`maxTransitions must be a safe integer >= 1, got ${String(maxTransitions)}`);
  }
  return maxTransitions;
}

/**
 * Shared transition mechanism: the raw admissible run from (1, 0, 1), produced lazily, one transition at a time.
 * Yields state 0 = (1, 0, 1) and then, for t = 1, 2, ..., the state reached by the t-th transition.
 * Each state is { t, a, b, k, m, choice }, where m is the multiplier used to reach it.
 * The consumer decides when to stop; producing state t costs exactly t transitions, and asking for a state
 * beyond maxTransitions throws (semantics: at most maxTransitions transitions are ever performed).
 */
export function* rawTransitions(n, { tie = 'smaller', maxTransitions = DEFAULT_MAX_TRANSITIONS } = {}) {
  checkLimit(maxTransitions);
  if (tie !== 'smaller' && tie !== 'larger') throw new RangeError(`tie must be 'smaller' or 'larger'`);
  let s = { a: 1n, b: 0n, k: 1n };
  yield { t: 0, ...s, m: null, choice: null };
  for (let t = 1; ; t++) {
    if (t > maxTransitions) throw new Error(`practical transition limit ${maxTransitions} reached (not a mathematical bound)`);
    let choice;
    if (t === 1) {
      // time 0 -> 1 uses m = a0 (ChakravalaProgram.rawM n 0 = a0 n); at k = 1 every m is admissible.
      const m0 = a0(n);
      choice = { m: m0, K: 1n, residue: 0n, candidates: [{ m: m0, dist: abs(m0 * m0 - n) }], tie: false };
    } else {
      choice = chooseMultiplier(n, s, tie);
    }
    const next = rawStep(n, choice.m, s);
    if (next.a * next.a - n * next.b * next.b !== next.k) throw new Error('invariant a² − n·b² = k broken');
    s = next;
    yield { t, ...s, m: choice.m, choice };
  }
}

/** Run the shared mechanism until stop(state) holds for some t >= 1; returns the states 0..t. */
function runUntil(n, stop, opts) {
  const states = [];
  for (const st of rawTransitions(n, opts)) {
    states.push(st);
    if (st.t >= 1 && stop(st)) return states;
  }
  throw new Error('unreachable');
}

/**
 * The raw admissible run from (1, 0, 1), until the first time with k = +1 (the ordinary run).
 * Returns { n, states } where states[t] = { t, a, b, k, m, choice }.
 */
export function rawRun(nIn, opts = {}) {
  const n = requireValid(nIn);
  return { n, states: runUntil(n, (st) => st.k === 1n, opts) };
}

/**
 * ChakravalaHistorical.shortcutValue, with a description of the composition used. Exact integer arithmetic.
 * Only defined here for valid states (a² − n·b² = k) with eligible signed norm k in {±1, ±2, ±4}; anything else
 * is rejected rather than given a misleading branch description.
 */
export function shortcutValue(n, s) {
  if (typeof n !== 'bigint' || typeof s?.a !== 'bigint' || typeof s?.b !== 'bigint' || typeof s?.k !== 'bigint') {
    throw new TypeError('shortcutValue expects BigInt n and a state with BigInt a, b, k');
  }
  if (!isEligible(s.k)) throw new RangeError(`shortcutValue: k = ${s.k} is not an eligible norm (±1, ±2, ±4)`);
  if (s.a * s.a - n * s.b * s.b !== s.k) throw new RangeError('shortcutValue: state does not satisfy a² − n·b² = k');
  const A = abs(s.a), B = abs(s.b), k = s.k;
  if (k === 1n) return { x: A, y: B, branch: 'k = +1', operation: 'no composition: (A, B) already satisfies A² − n·B² = 1', steps: [] };
  if ((k === 4n || k === -4n) && A % 2n === 1n) {
    // (A + B√n)/2 has norm ±1 in Z[(1+√n)/2]; its cube lies in Z[√n].
    const c = exactDiv(A * (A * A + (k === 4n ? -3n : 3n)), 2n, 'cube x');
    const d = exactDiv(B * (A * A + (k === 4n ? -1n : 1n)), 2n, 'cube y');
    if (k === 4n) {
      return { x: c, y: d, branch: 'k = +4, A odd', operation: 'cube of (A + B√n)/2: (A(A² − 3)/2, B(A² − 1)/2)', steps: [{ label: 'cube', x: c, y: d, norm: c * c - n * d * d }] };
    }
    const x = c * c + n * d * d, y = 2n * c * d;
    return { x, y, branch: 'k = −4, A odd', operation: 'cube of (A + B√n)/2 gives (c, d) = (A(A² + 3)/2, B(A² + 1)/2) with c² − n·d² = −1; then square: (c² + n·d², 2cd)', steps: [{ label: 'cube', x: c, y: d, norm: c * c - n * d * d }, { label: 'square', x, y, norm: x * x - n * y * y }] };
  }
  const K = abs(k);
  const x = exactDiv(A * A + n * B * B, K, 'square x'), y = exactDiv(2n * A * B, K, 'square y');
  const branch = k === -1n ? 'k = −1' : (K === 4n ? `k = ${k > 0n ? '+' : '−'}4, A even` : `k = ${k > 0n ? '+' : '−'}2`);
  return { x, y, branch, operation: `square (bhāvanā of the state with itself), divide by |k| = ${K}: ((A² + n·B²)/${K}, 2AB/${K})`, steps: [{ label: 'square', x, y, norm: x * x - n * y * y }] };
}

/**
 * Historical Chakravala: runs the shared mechanism and stops at the first time U >= 1 whose signed norm is
 * eligible, then composes immediately. It never computes states beyond U.
 */
export function historical(nIn, opts = {}) {
  const n = requireValid(nIn);
  const states = runUntil(n, (st) => isEligible(st.k), opts);
  const U = states.length - 1;
  // ChakravalaFuel.histFuel = 2n^3 + 1; U <= histFuel is proved (adm_first_le_histFuel). A violation would be a bug.
  if (BigInt(U) > 2n * n * n * n + 1n) throw new Error('U exceeds the proved bound 2n³ + 1 (implementation error)');
  const sU = states[U];
  return { n, U, state: sU, ...shortcutValue(n, sU), states };
}

/** Ordinary two-sided cyclic Chakravala: continues to the first time T >= 1 with k = +1. */
export function ordinary(nIn, opts = {}) {
  const n = requireValid(nIn);
  const states = runUntil(n, (st) => st.k === 1n, opts);
  const T = states.length - 1;
  const s = states[T];
  return { n, T, x: abs(s.a), y: abs(s.b), states };
}

/**
 * Regular continued fraction of sqrt(n). Stage i >= 1 carries the convergent p_{i-1}/q_{i-1}; I is the first
 * stage with p_{i-1}^2 - n q_{i-1}^2 = +1 (ChakravalaSteps indexing). Also returns the period length.
 */
export function continuedFraction(nIn, { maxStages = 10_000_000 } = {}) {
  const n = requireValid(nIn);
  const r = isqrt(n);
  let P = 0n, Q = 1n, aq = r;
  let pPrev = 1n, p = r, qPrev = 0n, q = 1n;
  const quotients = [r];
  let period = null;
  let i = 1;
  while (p * p - n * q * q !== 1n) {
    P = aq * Q - P; Q = exactDiv(n - P * P, Q, 'continued fraction'); aq = (r + P) / Q;
    quotients.push(aq);
    if (period === null && aq === 2n * r) period = quotients.length - 1;
    [pPrev, p] = [p, aq * p + pPrev]; [qPrev, q] = [q, aq * q + qPrev];
    i++;
    if (i > maxStages) throw new Error('practical stage limit reached');
  }
  if (period === null) { // fundamental reached before the first 2r appeared; extend to find the period
    let P2 = P, Q2 = Q, a2 = aq, len = quotients.length;
    while (period === null) { P2 = a2 * Q2 - P2; Q2 = (n - P2 * P2) / Q2; a2 = (r + P2) / Q2; if (a2 === 2n * r) period = len; len++; }
  }
  return { n, I: i, x: p, y: q, quotients, period };
}

/** Full comparison used by the web page and tests. */
export function compare(nIn, opts = {}) {
  const n = requireValid(nIn);
  const h = historical(n, opts), o = ordinary(n, opts), cf = continuedFraction(n);
  const pell = (x, y) => x * x - n * y * y;
  const savings = o.T - h.U;
  return {
    n, historical: h, ordinary: o, cf,
    U: h.U, T: o.T, I: cf.I,
    savings, savingsPercentTimes100: (BigInt(savings) * 10000n) / BigInt(o.T), // floor of percentage × 100
    pellHistorical: pell(h.x, h.y), pellOrdinary: pell(o.x, o.y), pellCF: pell(cf.x, cf.y),
    agree: h.x === o.x && h.y === o.y && o.x === cf.x && o.y === cf.y,
    ties: o.states.filter((s) => s.choice && s.choice.tie).length,
  };
}

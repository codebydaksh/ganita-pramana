// Tantrasangraha sine (jya) computations, kept in separate, labelled layers:
//   1. EXACT   the TS recursion for the 24 tabular Rsines in exact rational arithmetic (BigInt fractions);
//   2. PRINTED the table as transcribed from Ramasubramanian & Sriram 2011 (R-S), Table 2.1, p. 64, "From TS" column;
//   3. H1      historical interpolation (TS 2.2, R-S p. 54) in the table, and its reverse ("viparyayat");
//   4. M       modern floating-point trigonometry with the same trijya (a modern substitution, not a historical rule).
// H2 (TS 2.10-13, R-S pp. 64-67, second-order correction from the nearest tabular point) is FORWARD only. It is not a
// planetary layer: no numerical inverse of H2 is implemented, and H2 is not globally continuous or monotonic (it jumps
// where the nearest tabular point changes; see rsinH2FromPoint and the tests).
// Historical inverse procedures, kept separate from each other and from the reverse of H1 (none is a planetary layer):
//   * arcTS214    TS 2.14 (R-S section 2.6, p. 68-70): arc difference = 2R / cheda, cheda = (sum of kotijyas)/(difference
//                 of jyas), starting from the tabular jya nearest the given one;
//   * arcAvisesa  TS 2.37 with the Laghu-vivrti avisesa-karma (R-S section 2.15, pp. 90-93): iterate
//                 D = (jya + D)^3 / (6 R^2), arc = jya + D; R^2 = 11818103 as stated in TS 2.38;
//   * smallArcLookup  TS 2.38-39 look-up (R-S Table 2.2, p. 94): only for a jya equal to a listed value.
//
// Units: arcs in minutes (21600' = 360 deg) for the table and H2; the H1/M convenience functions take degrees.
// The trijya used in formulas is TRIJYA = 3438'. The TS recursion itself ends at J24 = 3437'27" (printed, rounded to the
// second); the exact rational J24 of the recursion is TS_J24_EXACT, slightly different from the printed value. Neither
// equals 3438: this discrepancy is in the source and is preserved, not tuned.
// This file is a JavaScript reconstruction tested against the printed tables; it is not formally verified.

// ------------------------------------------------------------------ exact rationals (BigInt), minimal
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
export const rat = (num, den = 1n) => {
  num = BigInt(num); den = BigInt(den);
  if (den === 0n) throw new RangeError('zero denominator');
  if (den < 0n) { num = -num; den = -den; }
  const g = gcd(num, den) || 1n;
  return Object.freeze({ num: num / g, den: den / g });
};
export const ratAdd = (x, y) => rat(x.num * y.den + y.num * x.den, x.den * y.den);
export const ratSub = (x, y) => rat(x.num * y.den - y.num * x.den, x.den * y.den);
export const ratDiv = (x, y) => rat(x.num * y.den, x.den * y.num);
export const ratEq = (x, y) => x.num === y.num && x.den === y.den;
/** Nearest-integer division for nonnegative rationals (ties upward); used only for rounding to printed precision. */
const roundNonneg = (num, den) => (2n * num + den) / (2n * den);
/** Conversion to Number for display or floating layers (the only lossy step). */
export function ratToNumber(x) {
  const neg = x.num < 0n, n = neg ? -x.num : x.num;
  const v = Number(n / x.den) + Number(((n % x.den) * 10n ** 17n) / x.den) / 1e17;
  return neg ? -v : v;
}

// ------------------------------------------------------------------ layer 1: exact TS recursion (TS 2.3b-5, R-S p. 56)
export const TS_FIRST_JYA = rat(224 * 60 + 50, 60); // 224'50" in minutes
export const TS_DIVISOR = rat(467, 2); // 233 1/2
export const TRIJYA = 3438; // minutes; R-S p. 53: R = 21600/(2 pi) ~ 3437.75 ~ 3438
export const ARC_STEP = 225; // minutes per tabulated step (5400'/24)

/** J0..J24 in minutes, exact: J1 = D1 = 224'50"; D(i+1) = D(i) - J(i)/233.5; J(i+1) = J(i) + D(i+1). */
export function tsTableExact() {
  const J = [rat(0), TS_FIRST_JYA];
  let D = TS_FIRST_JYA;
  for (let i = 1; i < 24; i++) { D = ratSub(D, ratDiv(J[i], TS_DIVISOR)); J.push(ratAdd(J[i], D)); }
  return J;
}

/** Laghu-vivrti variant (R-S p. 60): J1 = 224'50"22''', divisor 233 + 32/60. Exact. */
export function lvTableExact() {
  const first = rat((224 * 60 + 50) * 60 + 22, 3600), div = rat(233 * 60 + 32, 60);
  const J = [rat(0), first];
  let D = first;
  for (let i = 1; i < 24; i++) { D = ratSub(D, ratDiv(J[i], div)); J.push(ratAdd(J[i], D)); }
  return J;
}

/** Round an exact nonnegative value in minutes to [minutes, seconds] (nearest second). */
export function toMinSec(x) {
  if (x.num < 0n) throw new RangeError('toMinSec expects a nonnegative value');
  const s = roundNonneg(x.num * 60n, x.den);
  return [Number(s / 60n), Number(s % 60n)];
}
/** Truncate an exact nonnegative value in minutes to [minutes, seconds, thirds]. */
export function toMinSecThirdTrunc(x) {
  if (x.num < 0n) throw new RangeError('toMinSecThirdTrunc expects a nonnegative value');
  const t = (x.num * 3600n) / x.den;
  return [Number(t / 3600n), Number((t / 60n) % 60n), Number(t % 60n)];
}

// ------------------------------------------------------------------ layer 2: printed source table (transcription)
// R-S Table 2.1, p. 64, "From TS" column, J1..J24, [minutes, seconds]; transcribed and checked against the page image.
export const TS_TABLE_PRINTED = Object.freeze([[224, 50], [448, 42], [670, 39], [889, 44], [1105, 0], [1315, 32], [1520, 26], [1718, 49], [1909, 51], [2092, 42], [2266, 35], [2430, 45], [2584, 32], [2727, 14], [2858, 15], [2977, 2], [3083, 3], [3175, 53], [3255, 6], [3320, 24], [3371, 27], [3408, 5], [3430, 7], [3437, 27]].map(Object.freeze));
// Same table, "LV" column, [minutes, seconds, thirds], printed values (including the three recorded discrepancies).
export const LV_TABLE_PRINTED = Object.freeze([[224, 50, 21], [448, 42, 58], [670, 40, 16], [887, 45, 17], [1105, 1, 41], [1315, 34, 11], [1520, 28, 41], [1718, 52, 32], [1909, 54, 46], [2092, 46, 19], [2266, 40, 10], [2430, 51, 40], [2585, 38, 37], [2727, 21, 31], [2858, 23, 42], [2977, 11, 30], [3083, 14, 23], [3176, 5, 7], [3255, 19, 50], [3320, 38, 11], [3371, 43, 24], [3408, 22, 20], [3430, 25, 35], [3437, 47, 29]].map(Object.freeze));
// Printed LV entries that differ from the LV rule truncated to thirds. Units: the leading entry is ARCMINUTES.
export const LV_PRINTED_DISCREPANCIES = Object.freeze([
  Object.freeze({ index: 1, printed: [224, 50, 21], rule: [224, 50, 22], note: 'the LV text itself states 224\'50"22\'\'\'' }),
  Object.freeze({ index: 4, printed: [887, 45, 17], rule: [889, 45, 17], note: 'leading arcminute figure differs by 2 (other columns: 889)' }),
  Object.freeze({ index: 13, printed: [2585, 38, 37], rule: [2584, 38, 37], note: 'leading arcminute figure differs by 1 (other columns: 2584)' }),
]);

/** Tabular Rsines J0..J24 in minutes as Numbers: 'printed' (to seconds, as in R-S) or 'exact' (rule, then converted). */
export function tableMinutes(kind = 'printed') {
  if (kind === 'printed') return [0, ...TS_TABLE_PRINTED.map(([m, s]) => m + s / 60)];
  if (kind === 'exact') return tsTableExact().map(ratToNumber);
  throw new RangeError(`table kind must be 'printed' or 'exact', got ${String(kind)}`);
}

// J24, the last tabular Rsine. PRINTED: 3437'27" (R-S Table 2.1, rounded to the second). EXACT: the rational value
// produced by the recursion, 3437.4539...' (not equal to 3437'27" = 3437.45', and not equal to the trijya 3438').
export const TS_J24_PRINTED = Object.freeze([3437, 27]);
export const TS_J24_EXACT = tsTableExact()[24];

// ------------------------------------------------------------------ helpers
const finite = (x, what) => { if (typeof x !== 'number' || !Number.isFinite(x)) throw new TypeError(`${what} must be a finite number`); return x; };
const norm360 = (d) => ((d % 360) + 360) % 360;

/** Reduce an arc (degrees) to a first-quadrant arc in minutes with the sign of the sine (quadrant symmetry). */
function reduce(arcDeg) {
  let m = norm360(arcDeg) * 60, s = 1;
  if (m >= 10800) { m -= 10800; s = -1; }
  if (m > 5400) m = 10800 - m;
  return { m, s };
}

// ------------------------------------------------------------------ layer 3: H1 (TS 2.2) and its reverse
/** jya of a first-quadrant arc in minutes (0..5400) by TS 2.2: J_i + r (J_{i+1} - J_i) / 225. */
export function jyaQuadrantH1(arcMin, { table = 'printed' } = {}) {
  finite(arcMin, 'arc');
  if (arcMin < 0 || arcMin > 5400) throw new RangeError('first-quadrant arc must be within 0..5400 minutes');
  const J = tableMinutes(table);
  const i = Math.min(23, Math.floor(arcMin / ARC_STEP));
  return J[i] + (arcMin - ARC_STEP * i) * (J[i + 1] - J[i]) / ARC_STEP;
}
/** H1 Rsine of any arc in degrees, in minutes (quadrant symmetry applied). */
export function rsinH1(arcDeg, opts) { const { m, s } = reduce(finite(arcDeg, 'arc')); return s * jyaQuadrantH1(m, opts) + 0; } // + 0 turns -0 into 0
/** H1 Rcosine: Rsin(arc + 90 deg). */
export const rcosH1 = (arcDeg, opts) => rsinH1(norm360(finite(arcDeg, 'arc')) + 90, opts); // reduce first: huge x + 90 === x
/**
 * Reverse of TS 2.2: the arc (degrees, in -90..90) whose H1 Rsine is `value` (minutes).
 * Domain: |value| <= J24 of the chosen table. Values outside are REJECTED, not clamped.
 */
export function arcH1(value, { table = 'printed' } = {}) {
  finite(value, 'jya value');
  const J = tableMinutes(table), a = Math.abs(value);
  if (a > J[24]) throw new RangeError(`|jya| = ${a} exceeds the largest tabular value J24 = ${J[24]} (no clamping)`);
  let i = 0;
  while (i < 23 && J[i + 1] < a) i++;
  const arcMin = ARC_STEP * i + ARC_STEP * (a - J[i]) / (J[i + 1] - J[i]);
  return Math.sign(value) * arcMin / 60;
}

// ------------------------------------------------------------------ H2 forward (TS 2.10-13; R-S eqs. 2.39-2.44)
export const H2_DIVISOR_NUMERATOR = 13751; // D = 13751 / (2 d), d in minutes (R-S eq. 2.43)
/** Selection convention of rsinH2: the NEAREST tabular point; at an exact midpoint (d = 112.5') the LOWER point. */
export const H2_SELECTION = 'nearest tabular point; midpoint -> lower point';

/**
 * H2 evaluated from a CHOSEN tabular point i (0..24) for a first-quadrant arc in minutes (0..5400). |arc - 225 i| <= 225.
 *   arc = i*225 + d:  dorjya = J_i + (2/D) (kotijya_i - J_i/D)
 *   arc = i*225 - d:  dorjya = J_i - (2/D) (kotijya_i + J_i/D)
 * with kotijya_i = J_{24-i}. Exposed so that the two one-sided values at a midpoint can be compared; no smoothing.
 */
export function rsinH2FromPoint(arcMin, i, { table = 'printed' } = {}) {
  finite(arcMin, 'arc');
  if (arcMin < 0 || arcMin > 5400) throw new RangeError('first-quadrant arc must be within 0..5400 minutes');
  if (!Number.isInteger(i) || i < 0 || i > 24) throw new RangeError('tabular index must be an integer 0..24');
  const signed = arcMin - ARC_STEP * i;
  if (Math.abs(signed) > ARC_STEP) throw new RangeError('arc must lie within one step (225\') of the chosen tabular point');
  const J = tableMinutes(table);
  if (signed === 0) return J[i];
  const d = Math.abs(signed), D = H2_DIVISOR_NUMERATOR / (2 * d), dor = J[i], kot = J[24 - i];
  return signed > 0 ? dor + (2 / D) * (kot - dor / D) : dor - (2 / D) * (kot + dor / D);
}
/**
 * H2 Rsine of any arc (degrees), in minutes, from the nearest tabular point (H2_SELECTION). Forward only.
 * Not continuous at the midpoints 225 (i + 1/2) minutes, and therefore not monotonic there; no inverse is implemented
 * and none should be assumed unique.
 */
export function rsinH2(arcDeg, opts = {}) {
  const { m, s } = reduce(finite(arcDeg, 'arc'));
  const lower = Math.floor(m / ARC_STEP), dLow = m - ARC_STEP * lower;
  const i = Math.min(24, dLow <= ARC_STEP / 2 ? lower : lower + 1);
  return s * rsinH2FromPoint(m, i, opts) + 0;
}

// ------------------------------------------------------------------ historical inverse procedures (not layers)
/**
 * TS 2.14 (R-S section 2.6, eqs. 2.55-2.61): arc of a jya `value` (minutes), returned in degrees in -90..90.
 * Take the tabular jya J_i nearest |value| (ties: the lower point); cheda = (kotijya + kotijya_i) / (|value| - J_i);
 * arc difference = 2 * trijya / cheda; arc = 225 i + difference.
 * kotijya_i = J_{24-i} from the table. ASSUMPTION (not stated in TS 2.14): the kotijya of the given jya is obtained by
 * sqrt(R^2 - jya^2) with R = TRIJYA (the relation of R-S eq. 2.53). Domain |value| <= J24 of the chosen table.
 */
export function arcTS214Detail(value, { table = 'printed' } = {}) {
  finite(value, 'jya value');
  const J = tableMinutes(table), a = Math.abs(value);
  if (a > J[24]) throw new RangeError(`|jya| = ${a} exceeds the largest tabular value J24 = ${J[24]} (no clamping)`);
  let i = 0;
  for (let k = 1; k <= 24; k++) if (Math.abs(J[k] - a) < Math.abs(J[i] - a)) i = k; // strict: ties keep the lower point
  const kotiGiven = Math.sqrt(TRIJYA * TRIJYA - a * a), kotiTab = J[24 - i];
  let diff = 0, cheda = Infinity;
  if (a !== J[i]) { cheda = (kotiGiven + kotiTab) / (a - J[i]); diff = 2 * TRIJYA / cheda; }
  const arcMin = ARC_STEP * i + diff;
  return { index: i, tabularJya_min: J[i], kotijyaTabular_min: kotiTab, kotijyaGiven_min: kotiGiven, cheda, arcDifference_min: diff,
    arc_min: Math.sign(value) * arcMin + 0, arc_deg: Math.sign(value) * arcMin / 60 + 0 };
}
export const arcTS214 = (value, opts) => arcTS214Detail(value, opts).arc_deg;

/** TS 2.38: the square of the trijya, 11818103 (minutes^2), used by the small-arc rules. */
export const TRIJYA_SQUARE_TS238 = 11818103;
/**
 * TS 2.37 with the Laghu-vivrti avisesa-karma (R-S eqs. 2.99-2.102): D_1 = l^3/(6R^2), D_k = (l + D_{k-1})^3/(6R^2),
 * repeated until D no longer changes; arc = l + D (minutes). R^2 = 11818103 (TS 2.38).
 * Intended for small arcs (the text: cara, dohphala etc.). "No longer changes" is implemented as a MODERN stopping
 * tolerance |D_k - D_{k-1}| <= tol (default 1e-9 minute); failure to converge within maxIter is an error.
 */
export function arcAvisesa(value, { tol = 1e-9, maxIter = 100 } = {}) {
  finite(value, 'jya value');
  const l = Math.abs(value);
  if (l > TRIJYA) throw new RangeError(`|jya| = ${l} exceeds the trijya ${TRIJYA}`);
  const six = 6 * TRIJYA_SQUARE_TS238;
  let D = l ** 3 / six;
  for (let k = 2; k <= maxIter; k++) {
    const next = (l + D) ** 3 / six;
    if (!Number.isFinite(next) || next > TRIJYA) break;
    if (Math.abs(next - D) <= tol) return { arc_min: Math.sign(value) * (l + next) + 0, difference_min: next, iterations: k };
    D = next;
  }
  throw new RangeError(`avisesa iteration did not converge for |jya| = ${l} (the rule is for small arcs)`);
}

/**
 * Laghu-vivrti look-up table for small arcs (R-S Table 2.2, p. 94; TS 2.38-39): for i = 1..24, the jya whose cāpa
 * exceeds it by i seconds, and the textual cāpa, both [minutes, seconds] AS PRINTED ("286 60" and "304 60" kept).
 * Observation (tested): textual cāpa = jya + i" in every row, and the textual cāpa agrees with the cube root of
 * i * 11818103 / 10 to within 0..2.1". R-S eqs. 2.106-2.108 instead identify that cube root with the JYA; their own
 * "computed cāpa" column equals the cube root itself. This inconsistency is recorded, not resolved.
 */
export const SMALL_ARC_TABLE_PRINTED = Object.freeze([
  [[105, 43], [105, 44]], [[133, 11], [133, 13]], [[152, 26], [152, 29]], [[167, 46], [167, 50]], [[180, 43], [180, 48]],
  [[192, 2], [192, 8]], [[202, 8], [202, 15]], [[211, 20], [211, 28]], [[219, 47], [219, 56]], [[227, 38], [227, 48]],
  [[234, 58], [235, 9]], [[241, 52], [242, 4]], [[248, 24], [248, 37]], [[254, 36], [254, 50]], [[260, 31], [260, 46]],
  [[266, 10], [266, 26]], [[271, 36], [271, 53]], [[276, 48], [277, 6]], [[281, 50], [282, 9]], [[286, 40], [286, 60]],
  [[291, 22], [291, 43]], [[295, 55], [296, 17]], [[300, 18], [300, 41]], [[304, 36], [304, 60]],
].map((r) => Object.freeze(r.map(Object.freeze))));
/**
 * Look-up use (TS 2.39 as explained in Laghu-vivrti, R-S p. 95): only when |value| equals a listed jya (to within half
 * a second) is the listed number of seconds added. Returns { index, arc_min } or null; no interpolation is sourced.
 */
export function smallArcLookup(value) {
  finite(value, 'jya value');
  const sec = Math.abs(value) * 60;
  for (let i = 0; i < 24; i++) {
    const [m, s] = SMALL_ARC_TABLE_PRINTED[i][0];
    if (Math.abs(sec - (m * 60 + s)) <= 0.5) return { index: i + 1, arc_min: Math.sign(value) * (m * 60 + s + i + 1) / 60 };
  }
  return null;
}

// ------------------------------------------------------------------ layer 4: M (modern trigonometry, same trijya)
export const M_ARC_TOLERANCE = 1e-12; // relative; |v| may exceed R by at most this before rejection (rounding only)
// The arc is reduced modulo 360 BEFORE conversion to radians, so every finite input (even Number.MAX_VALUE) gives a
// finite result; the remainder operation on doubles is exact.
export const rsinM = (arcDeg) => TRIJYA * Math.sin(norm360(finite(arcDeg, 'arc')) * Math.PI / 180);
export const rcosM = (arcDeg) => TRIJYA * Math.cos(norm360(finite(arcDeg, 'arc')) * Math.PI / 180);
/** Modern inverse: degrees in -90..90. |value| <= R (1 + M_ARC_TOLERANCE); larger values are rejected. */
export function arcM(value) {
  finite(value, 'jya value');
  const q = value / TRIJYA;
  if (Math.abs(q) > 1 + M_ARC_TOLERANCE) throw new RangeError(`|jya| = ${Math.abs(value)} exceeds the trijya ${TRIJYA} (no clamping)`);
  return Math.asin(Math.max(-1, Math.min(1, q))) * 180 / Math.PI; // the clamp acts only inside the documented tolerance
}

/** Layer object used by the planetary engine: { name, rsin, rcos, arc } with arcs in degrees and values in minutes. */
export function sineLayer(name) {
  if (name === 'H1') return Object.freeze({ name, rsin: (d) => rsinH1(d), rcos: (d) => rcosH1(d), arc: (v) => arcH1(v) });
  if (name === 'M') return Object.freeze({ name, rsin: rsinM, rcos: rcosM, arc: arcM });
  throw new RangeError(`sine layer must be 'H1' or 'M', got ${String(name)} (H2 is forward-only and discontinuous; it is not a planetary layer)`);
}

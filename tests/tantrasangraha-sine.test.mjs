// Stage 1 tests: Tantrasangraha sine layers. Oracles: R-S 2011 Table 2.1 (p. 64), TS 2.2 and 2.3b-5.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {
  tsTableExact, lvTableExact, toMinSec, toMinSecThirdTrunc, TS_TABLE_PRINTED, LV_TABLE_PRINTED, LV_PRINTED_DISCREPANCIES,
  tableMinutes, jyaQuadrantH1, rsinH1, rcosH1, arcH1, rsinH2, rsinM, arcM, sineLayer, TRIJYA, ratToNumber, rat, ratEq,
  TS_FIRST_JYA, TS_DIVISOR, M_ARC_TOLERANCE,
  TS_J24_PRINTED, TS_J24_EXACT, rsinH2FromPoint, H2_SELECTION, arcTS214, arcTS214Detail, arcAvisesa, TRIJYA_SQUARE_TS238,
  SMALL_ARC_TABLE_PRINTED, smallArcLookup, rcosM,
} from '../site/engine/tantrasangraha-sine.js';

const R_TRUE = 10800 / Math.PI; // 3437.7467..., only for accuracy comparisons

test('exact TS recursion reproduces every printed "From TS" entry (24/24) to the second', () => {
  const J = tsTableExact();
  assert.equal(J.length, 25);
  assert.ok(ratEq(J[0], rat(0)));
  assert.ok(ratEq(J[1], TS_FIRST_JYA)); assert.ok(ratEq(TS_DIVISOR, rat(467, 2)));
  for (let i = 1; i <= 24; i++) assert.deepEqual(toMinSec(J[i]), TS_TABLE_PRINTED[i - 1], `J${i}`);
});

test('the recursion is exact: J2 = 2 J1 - J1^2/233.5 as rationals; values are BigInt fractions', () => {
  const J = tsTableExact();
  // J2 = J1 + (J1 - J1/233.5) = 2 J1 - J1 * 2/467
  const expect = rat(2n * J[1].num * 467n - 2n * J[1].num, 467n * J[1].den);
  assert.ok(ratEq(J[2], expect));
  assert.equal(typeof J[24].num, 'bigint');
});

test('J24 of the TS rule is 3437\'27" (to the second), not the trijya 3438 (source discrepancy preserved)', () => {
  const J24 = tsTableExact()[24];
  assert.deepEqual(toMinSec(J24), [3437, 27]);
  assert.equal(TRIJYA, 3438);
  assert.ok(ratToNumber(J24) < TRIJYA);
  assert.ok(Math.abs(ratToNumber(J24) - 3437.454) < 0.01);
});

test('LV rule truncated to thirds reproduces the printed LV column except exactly the three recorded entries', () => {
  const J = lvTableExact(), diffs = [];
  for (let i = 1; i <= 24; i++) {
    const got = toMinSecThirdTrunc(J[i]);
    if (JSON.stringify(got) !== JSON.stringify(LV_TABLE_PRINTED[i - 1])) diffs.push({ index: i, printed: LV_TABLE_PRINTED[i - 1], rule: got });
  }
  assert.deepEqual(diffs, LV_PRINTED_DISCREPANCIES.map(({ index, printed, rule }) => ({ index, printed: [...printed], rule: [...rule] })));
});

test('printed and exact tables agree to within half a second', () => {
  const p = tableMinutes('printed'), e = tableMinutes('exact');
  for (let i = 0; i <= 24; i++) assert.ok(Math.abs(p[i] - e[i]) <= 0.5 / 60 + 1e-12, `J${i}`);
  assert.throws(() => tableMinutes('other'), RangeError);
});

test('H1 endpoints and tabular points: exact table values, zero at 0 and 180, J24 at 90', () => {
  const J = tableMinutes('printed');
  for (let i = 0; i <= 24; i++) assert.equal(jyaQuadrantH1(225 * i), J[i]);
  assert.equal(rsinH1(0), 0); assert.equal(rsinH1(90), J[24]);
  assert.equal(rsinH1(180), 0); assert.equal(rsinH1(270), -J[24]); assert.equal(rsinH1(360), 0);
});

test('H1 interpolation is linear between tabular points (TS 2.2)', () => {
  const J = tableMinutes('printed');
  assert.equal(jyaQuadrantH1(225 * 3 + 100), J[3] + 100 * (J[4] - J[3]) / 225);
  assert.ok(Math.abs(rsinH1(30) - (J[8])) < 1e-12); // 30 deg = 1800' = 8 x 225'
});

test('H1 quadrant symmetry: sin(180 - x) = sin x, sin(-x) = -sin x, sin(x + 360) = sin x, cos x = sin(x + 90)', () => {
  for (let x = -720; x <= 720; x += 7.3) {
    assert.ok(Math.abs(rsinH1(180 - x) - rsinH1(x)) < 1e-9, `x=${x}`);
    assert.ok(Math.abs(rsinH1(-x) + rsinH1(x)) < 1e-9);
    assert.ok(Math.abs(rsinH1(x + 360) - rsinH1(x)) < 1e-9);
    assert.ok(Math.abs(rcosH1(x) - rsinH1(x + 90)) < 1e-9); // R2: rcosH1 reduces mod 360 first (rounding-level change)
  }
});

test('H1 is strictly increasing on the first quadrant', () => {
  let prev = -1;
  for (let m = 0; m <= 5400; m += 3) { const v = jyaQuadrantH1(m); assert.ok(v > prev); prev = v; }
});

test('H1 reverse inverts the forward rule on [-90, 90] and is exact at tabular points', () => {
  for (let d = -90; d <= 90; d += 0.37) assert.ok(Math.abs(arcH1(rsinH1(d)) - d) < 1e-9, `d=${d}`);
  const J = tableMinutes('printed');
  for (let i = 0; i <= 24; i++) assert.ok(Math.abs(arcH1(J[i]) - 225 * i / 60) < 1e-12);
});

test('H1 accuracy against true sine (radius 3437.75): worst about 2.12 arcminutes (observation; interpolation sag ~1.84\' plus table offset)', () => {
  let worst = 0;
  for (let d = 0; d <= 90; d += 0.05) worst = Math.max(worst, Math.abs(rsinH1(d) - R_TRUE * Math.sin(d * Math.PI / 180)));
  assert.ok(worst > 1.8 && worst < 2.2, `worst ${worst}`);
});

test('H2 forward: exact at tabular points; worst about 0.30 arcminute against true sine, limited by the table (J24 = 3437.45 vs 3437.75) (observation)', () => {
  const J = tableMinutes('printed');
  for (let i = 0; i <= 24; i++) assert.equal(rsinH2(225 * i / 60), J[i]);
  let w1 = 0, w2 = 0;
  for (let d = 0.01; d < 90; d += 0.05) {
    const t = R_TRUE * Math.sin(d * Math.PI / 180);
    w1 = Math.max(w1, Math.abs(rsinH1(d) - t)); w2 = Math.max(w2, Math.abs(rsinH2(d) - t));
  }
  assert.ok(w2 < 0.31 && w2 < w1 / 5, `H1 ${w1}, H2 ${w2}`);
  // symmetry
  assert.ok(Math.abs(rsinH2(200) + rsinH2(20)) < 1e-9);
});

test('H2 follows R-S eqs. 2.41/2.42 literally (spot check from the lower and upper tabular point)', () => {
  const J = tableMinutes('printed');
  // arc 2300' : nearest tabular point 2250' (i = 10), d = 50  -> beyond
  let D = 13751 / 100;
  assert.ok(Math.abs(rsinH2(2300 / 60) - (J[10] + (2 / D) * (J[14] - J[10] / D))) < 1e-12);
  // arc 2420' : nearest tabular point 2475' (i = 11), d = 55 -> short
  D = 13751 / 110;
  assert.ok(Math.abs(rsinH2(2420 / 60) - (J[11] - (2 / D) * (J[13] + J[11] / D))) < 1e-12);
});

test('modern layer: same trijya, inverse within documented tolerance, out-of-domain rejected', () => {
  assert.equal(rsinM(90), TRIJYA);
  assert.ok(Math.abs(arcM(rsinM(33.3)) - 33.3) < 1e-12);
  assert.equal(arcM(TRIJYA * (1 + M_ARC_TOLERANCE / 2)), 90);
  assert.throws(() => arcM(TRIJYA * 1.001), RangeError);
});

test('invalid inputs: H1 reverse rejects values above J24 (no clamping), non-numbers, bad layers', () => {
  const J24 = tableMinutes('printed')[24];
  assert.throws(() => arcH1(J24 + 1e-9), RangeError);
  assert.throws(() => arcH1(TRIJYA), RangeError); // 3438 > J24: the R/J24 mismatch is visible here
  assert.equal(arcH1(J24), 90);
  for (const bad of [NaN, Infinity, '10', null, undefined]) {
    assert.throws(() => rsinH1(bad), TypeError); assert.throws(() => arcH1(bad), TypeError);
    assert.throws(() => rsinM(bad), TypeError); assert.throws(() => rsinH2(bad), TypeError);
  }
  assert.throws(() => jyaQuadrantH1(-1), RangeError); assert.throws(() => jyaQuadrantH1(5400.1), RangeError);
  assert.throws(() => sineLayer('H2'), RangeError); assert.throws(() => sineLayer('SS'), RangeError);
  assert.throws(() => toMinSec(rat(-1)), RangeError);
});

// ------------------------------------------------------------------ Sprint 2 R2 additions
test('R2: printed J24 and exact J24 are distinct values, and neither is the trijya', () => {
  assert.deepEqual(TS_J24_PRINTED, [3437, 27]);
  const exact = ratToNumber(TS_J24_EXACT), printed = 3437 + 27 / 60;
  assert.deepEqual(toMinSec(TS_J24_EXACT), [3437, 27]); // the exact value ROUNDS to the printed one
  assert.ok(exact !== printed && Math.abs(exact - printed) < 0.5 / 60);
  assert.ok(Math.abs((exact - printed) * 60 - 0.174) < 0.001); // about 0.174" above the printed value
  assert.equal(tableMinutes('printed')[24], printed); assert.equal(tableMinutes('exact')[24], exact);
  assert.ok(exact < TRIJYA && printed < TRIJYA);
});

test('R2: modern layer reduces the arc before radians: finite for every finite input, periodic, sine and cosine consistent', () => {
  const big = Number.MAX_VALUE, r = big % 360;
  for (const f of [rsinM, rcosM]) {
    assert.ok(Number.isFinite(f(big)) && Number.isFinite(f(-big)));
    assert.equal(f(big), f(r));
  }
  assert.ok(Math.abs(rsinM(big) ** 2 + rcosM(big) ** 2 - TRIJYA ** 2) < 1e-6);
  assert.ok(Math.abs(rsinM(1e300) - rsinM(1e300 % 360)) < 1e-9);
  assert.ok(Number.isFinite(rcosH1(big)) && Math.abs(rcosH1(big) - rsinH1(r + 90)) < 1e-9);
  assert.throws(() => rsinM(Infinity), TypeError); assert.throws(() => rcosM(NaN), TypeError); assert.throws(() => rsinM('30'), TypeError);
});

test('R2: H2 is discontinuous where the nearest tabular point changes (documented, not smoothed)', () => {
  assert.equal(H2_SELECTION, 'nearest tabular point; midpoint -> lower point');
  const mid = 43.125 * 60; // 11.5 steps: between tabular points 11 and 12
  const fromLower = rsinH2FromPoint(mid, 11), fromUpper = rsinH2FromPoint(mid, 12);
  assert.equal(rsinH2(43.125), fromLower); // midpoint convention: the lower point
  assert.ok(Math.abs((fromUpper - fromLower) - (-0.045847)) < 1e-6); // downward jump of about 0.045847'
  const eps = 1e-7; // one-sided evaluations converge to the two different values
  assert.ok(Math.abs(rsinH2((mid - eps) / 60) - fromLower) < 1e-6);
  assert.ok(Math.abs(rsinH2((mid + eps) / 60) - fromUpper) < 1e-6);
  assert.ok(rsinH2((mid + eps) / 60) < rsinH2((mid - eps) / 60)); // hence not monotonic
  for (const table of ['printed', 'exact']) for (let i = 0; i < 24; i++) {
    const m = 225 * (i + 0.5), jump = rsinH2FromPoint(m, i + 1, { table }) - rsinH2FromPoint(m, i, { table });
    assert.ok(jump < 0 && jump > -0.05, `${table} midpoint ${i}: ${jump}`); // every midpoint jumps down (sampled tables)
  }
  assert.throws(() => rsinH2FromPoint(mid, 9), RangeError); assert.throws(() => rsinH2FromPoint(mid, 11.5), RangeError);
  assert.throws(() => sineLayer('H2'), RangeError);
});

test('R2: TS 2.14 inverse returns tabular arcs exactly and stays a separate procedure from the reverse of H1', () => {
  const J = tableMinutes('printed');
  for (let i = 0; i <= 24; i++) { assert.equal(arcTS214Detail(J[i]).arc_min, 225 * i); assert.equal(arcTS214Detail(J[i]).index, i); }
  const d = arcTS214Detail(950), e = arcTS214Detail(1000);
  assert.equal(d.index, 4); assert.equal(e.index, 5); // nearest by jya value: J4 = 889'44", J5 = 1105'
  assert.ok(e.arcDifference_min < 0); // the given jya lies below J5: the arc difference is subtracted
  assert.ok(Math.abs(d.cheda - (d.kotijyaGiven_min + d.kotijyaTabular_min) / (950 - J[4])) < 1e-12);
  assert.ok(Math.abs(d.arcDifference_min - 2 * TRIJYA / d.cheda) < 1e-12);
  assert.equal(arcTS214(-1000), -arcTS214(1000));
  assert.notEqual(arcTS214(1000), arcH1(1000)); // different rules give different arcs
  let mx = 0; // accuracy against modern arcs, inputs 3438 sin(theta), sampled every 0.01 deg in 0..60 deg
  for (let t = 0; t <= 60; t += 0.01) mx = Math.max(mx, Math.abs(arcTS214Detail(TRIJYA * Math.sin(t * Math.PI / 180)).arc_min - 60 * t));
  assert.ok(mx > 0.70 && mx < 0.75, `sampled max ${mx}`);
  assert.throws(() => arcTS214(J[24] + 0.01), RangeError); assert.throws(() => arcTS214(Infinity), TypeError);
});

test('R2: avisesa iteration (TS 2.37, Laghu-vivrti) and the TS 2.38 trijya square', () => {
  assert.equal(TRIJYA_SQUARE_TS238, 11818103);
  const r = arcAvisesa(TRIJYA * Math.sin(5 * Math.PI / 180));
  assert.ok(Math.abs(r.arc_min - 300) < 0.03 && r.iterations > 1);
  const again = (r.arc_min ** 3) / (6 * 11818103); // fixed point: D = (jya + D)^3 / (6 R^2)
  assert.ok(Math.abs(again - r.difference_min) < 1e-8);
  assert.equal(arcAvisesa(-500).arc_min, -arcAvisesa(500).arc_min);
  assert.throws(() => arcAvisesa(TRIJYA * Math.sin(70 * Math.PI / 180)), RangeError); // default budget (maxIter 100) exhausted; a fixed point exists here (threshold about 70.517 deg, 253 iterations needed)
  assert.throws(() => arcAvisesa(NaN), TypeError);
});

test('R2: small-arc look-up table (R-S Table 2.2) as printed, its internal relations, and exact-match use only', () => {
  assert.equal(SMALL_ARC_TABLE_PRINTED.length, 24);
  SMALL_ARC_TABLE_PRINTED.forEach(([[m, s], [cm, cs]], k) => {
    const i = k + 1, jya = m * 60 + s, capa = cm * 60 + cs;
    assert.equal(capa - jya, i); // textual capa = jya + i seconds in every row
    const cube = 60 * Math.cbrt(i * 11818103 / 10); // seconds
    assert.ok(capa - cube > -0.05 && capa - cube < 2.1, `row ${i}`); // the cube root matches the CAPA, not the jya
    const it = arcAvisesa(jya / 60).difference_min * 60; // the iteration reproduces the listed difference
    assert.ok(Math.abs(it - i) < 0.01, `row ${i}: ${it}`);
  });
  assert.deepEqual(smallArcLookup(105 + 43 / 60), { index: 1, arc_min: 105 + 44 / 60 });
  assert.equal(smallArcLookup(-(304 + 36 / 60)).arc_min, -305);
  assert.equal(smallArcLookup(200), null); // between listed values: no sourced rule, nothing returned
});

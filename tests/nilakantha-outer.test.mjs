// Stage 2 tests: Mars, Jupiter, Saturn by TS 2.60-2.67 and latitudes by TS 7.4b-7.6 (R-S 2011).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {
  OUTER_BODIES, DHRUVA_EXACT, MANDA_RATIO, SIGHRA_RATIO, meanLongitudeExact, meanLongitude, fourStep, latitude,
  outerPlanet, outerBothReadings, outerPlanetAtJD,
} from '../site/engine/nilakantha-outer.js';
import { TS_DHRUVA, TS_MANDOCCA, TS_NODE, TS_MAX_LAT, tsMean, nilakanthaFull } from '../site/engine/nilakantha.js';
import { ratToNumber, rat, ratEq, TRIJYA } from '../site/engine/tantrasangraha-sine.js';
import * as A from '../site/engine/astronomy.js';

const dms = (d) => { const s = Math.round((((d % 360) + 360) % 360) * 3600); return `${Math.floor(s / 3600)}d${String(Math.floor(s / 60) % 60).padStart(2, '0')}'${String(s % 60).padStart(2, '0')}"`; };
const AH = 1680548; // worked-example ahargana (spec section 5)

test('source constants: Table 1.7 (exact rationals = existing floats), Table 1.8, vv. 7.5b-6', () => {
  for (const b of ['mars', 'jupiter', 'saturn']) assert.ok(Math.abs(ratToNumber(DHRUVA_EXACT[b]) - TS_DHRUVA[b]) < 1e-12, b);
  assert.ok(ratEq(DHRUVA_EXACT.mars, rat(20867, 60))); // 11 rasi 17 deg 47 min
  assert.equal(TS_DHRUVA.mercury, -36 / 60); // minutes, per Table 1.7 and the Sanskrit liptika (R-S English says "seconds")
  assert.deepEqual([TS_MANDOCCA.mars, TS_MANDOCCA.jupiter, TS_MANDOCCA.saturn], [127, 172, 240]);
  assert.deepEqual([TS_NODE.mars, TS_NODE.jupiter, TS_NODE.saturn], [40, 80, 100]);
  assert.deepEqual([TS_MAX_LAT.mars, TS_MAX_LAT.jupiter, TS_MAX_LAT.saturn], [90, 60, 120]); // minutes; R-S p. 392 prose "19" is a misprint
});

test('ratios at their extremes match the stated formulas (Saturn 39/320 = (1/8)(1 - 1/40); Saturn sighra uses 9)', () => {
  assert.equal(MANDA_RATIO.saturn(0), 39 / 320); assert.equal(MANDA_RATIO.saturn(1), (1 / 8) * (1 - 1 / 40));
  assert.deepEqual([MANDA_RATIO.mars(0), MANDA_RATIO.mars(1)], [7 / 39, 8 / 39]);
  assert.deepEqual([MANDA_RATIO.jupiter(0), MANDA_RATIO.jupiter(1)], [7 / 82, 8 / 82]);
  assert.deepEqual([SIGHRA_RATIO.mars(0), SIGHRA_RATIO.mars(1)], [53 / 80, 51 / 80]);
  assert.deepEqual([SIGHRA_RATIO.jupiter(0), SIGHRA_RATIO.jupiter(1)], [16 / 80, 15 / 80]);
  assert.deepEqual([SIGHRA_RATIO.saturn(0), SIGHRA_RATIO.saturn(1)], [9 / 80, 8 / 80]);
});

test('exact mean longitudes for the worked example (rationals; independent Python check gave the same values)', () => {
  assert.ok(ratEq(meanLongitudeExact('sun', AH), rat(74249280, 210389)));
  assert.ok(ratEq(meanLongitudeExact('mars', AH), rat(25232367559n, 315583500n)));
  assert.ok(ratEq(meanLongitudeExact('jupiter', AH), rat(10232826533n, 31558350n)));
  assert.ok(ratEq(meanLongitudeExact('saturn', AH), rat(3201373018n, 78895875n)));
  for (const b of ['sun', ...OUTER_BODIES]) {
    assert.ok(Math.abs(meanLongitude(b, AH).deg - tsMean(b, AH)) < 1e-6, b); // floating tsMean agrees
    assert.equal(meanLongitude(b, AH).exact, true);
  }
  assert.equal(meanLongitude('mars', AH + 0.5).exact, false);
});

test('worked example, all twelve cases (body x layer x reading), to 1 arcsecond and 0.01 arcminute', () => {
  const W = {
    'mars H1 a': ["84d07'31\"", "67d41'30\"", "89d56'08\"", "55d27'45\"", 3844.56, 1.0260],
    'mars H1 b': ["84d07'31\"", "67d41'30\"", "89d46'17\"", "55d20'40\"", 3850.04, 1.0221],
    'mars M a': ["84d07'34\"", "67d41'36\"", "89d56'04\"", "55d28'07\"", 3844.98, 1.0265],
    'mars M b': ["84d07'34\"", "67d41'36\"", "89d46'13\"", "55d20'53\"", 3850.54, 1.0225],
    'jupiter H1 a': ["323d02'11\"", "325d23'59\"", "321d55'11\"", "326d48'25\"", 4022.76, -0.7535],
    'jupiter H1 b': ["323d02'11\"", "325d23'59\"", "321d54'51\"", "326d48'08\"", 4022.73, -0.7535],
    'jupiter M a': ["323d02'11\"", "325d23'54\"", "321d55'12\"", "326d48'23\"", 4023.08, -0.7540],
    'jupiter M b': ["323d02'11\"", "325d23'54\"", "321d54'52\"", "326d48'06\"", 4023.04, -0.7539],
    'saturn H1 a': ["39d24'57\"", "37d24'47\"", "37d53'36\"", "33d59'15\"", 3698.66, -1.6420],
    'saturn H1 b': ["39d24'57\"", "37d24'47\"", "37d53'36\"", "33d59'15\"", 3698.66, -1.6420],
    'saturn M a': ["39d24'57\"", "37d24'45\"", "37d53'39\"", "33d59'19\"", 3698.69, -1.6430],
    'saturn M b': ["39d24'57\"", "37d24'45\"", "37d53'39\"", "33d59'19\"", 3698.69, -1.6430],
  };
  for (const [key, [p1, p2, p3, p, K, lat]] of Object.entries(W)) {
    const [body, layer, reading] = key.split(' ');
    const r = outerPlanet(body, AH, { layer, reading });
    assert.deepEqual([dms(r.P1_deg), dms(r.P2_deg), dms(r.P3_deg), dms(r.P_deg)], [p1, p2, p3, p], key);
    assert.equal(r.finalHypotenuse_min.toFixed(2), K.toFixed(2), key);
    assert.equal(r.latitude.lat_deg.toFixed(4), lat.toFixed(4), key);
  }
});

test('structural: Saturn readings coincide; Mars and Jupiter readings differ; difference is reported', () => {
  for (const layer of ['H1', 'M']) {
    const s = outerBothReadings('saturn', AH, { layer });
    assert.equal(Math.abs(s.longitudeDifference_deg), 0);
    assert.equal(s.a.step3.ratio, s.b.step3.ratio); assert.equal(s.a.step3.arc_deg, s.b.step3.arc_deg);
    assert.notEqual(s.a.step3.radiusKendra_deg, s.b.step3.radiusKendra_deg); // the readings use different anomalies...
    const m = outerBothReadings('mars', AH, { layer });
    assert.ok(Math.abs(m.longitudeDifference_deg) > 0.1); // 7'05" (H1) at this date
  }
  assert.equal(dms(outerBothReadings('mars', AH, { layer: 'H1' }).longitudeDifference_deg), "0d07'05\"");
});

test('structural: zero anomalies give zero corrections; the M layer satisfies the sighra triangle identity', () => {
  for (const body of OUTER_BODIES) for (const reading of ['a', 'b']) {
    // theta0 = mandocca and sighrocca = theta0: every correction vanishes
    const r = fourStep(body, TS_MANDOCCA[body], TS_MANDOCCA[body], TS_MANDOCCA[body], { layer: 'M', reading });
    assert.ok(Math.abs(r.P_deg - TS_MANDOCCA[body]) < 1e-9 || Math.abs(r.P_deg - TS_MANDOCCA[body]) > 359.999999);
    // sighra kendra 180: no sighra arc
    const q = fourStep(body, TS_MANDOCCA[body], TS_MANDOCCA[body], TS_MANDOCCA[body] + 180, { layer: 'M', reading });
    assert.ok(Math.abs(q.step4.arc_deg) < 1e-9);
  }
  for (const body of OUTER_BODIES) {
    const r = outerPlanet(body, AH + 777, { layer: 'M', reading: 'a' });
    const s4 = r.step4, rs = s4.ratio * TRIJYA;
    const lhs = s4.hypotenuse_min * Math.sin((r.P3_deg - r.P_deg) * Math.PI / 180);
    const rhs = rs * Math.sin(s4.kendra_deg * Math.PI / 180);
    assert.ok(Math.abs(lhs - rhs) < 1e-8, body);
  }
});

test('ratios stay inside their stated ranges over many dates; latitude never exceeds greatest latitude x R / K', () => {
  for (const body of OUTER_BODIES) for (let k = 0; k < 200; k++) {
    const r = outerPlanet(body, 1_600_000 + k * 97, { layer: 'H1', reading: 'a' });
    const sr = { mars: [51 / 80, 53 / 80], jupiter: [15 / 80, 16 / 80], saturn: [8 / 80, 9 / 80] }[body];
    for (const st of [r.step2, r.step4]) assert.ok(st.ratio >= sr[0] - 1e-12 && st.ratio <= sr[1] + 1e-12);
    const bound = TS_MAX_LAT[body] * TRIJYA / r.finalHypotenuse_min;
    assert.ok(Math.abs(r.latitude.lat_min) <= bound + 1e-9);
  }
});

test('input validation: bodies, layers, readings, ahargana domain and types', () => {
  assert.throws(() => outerPlanet('venus', AH, { layer: 'M', reading: 'a' }), RangeError);
  assert.throws(() => outerPlanet('mars', AH, { layer: 'H2', reading: 'a' }), RangeError);
  assert.throws(() => outerPlanet('mars', AH, { layer: 'M' }), RangeError); // reading must be explicit
  assert.throws(() => outerPlanet('mars', AH, { layer: 'M', reading: 'c' }), RangeError);
  for (const bad of [-1, 3_000_001, Infinity]) assert.throws(() => outerPlanet('mars', bad, { layer: 'M', reading: 'a' }));
  assert.throws(() => outerPlanet('mars', '1680548', { layer: 'M', reading: 'a' }), TypeError);
  assert.throws(() => meanLongitudeExact('mars', 1.5), RangeError);
  assert.throws(() => fourStep('mars', NaN, 127, 0, { layer: 'M', reading: 'a' }), TypeError);
  assert.throws(() => latitude('mars', 10, 0, 'M'), RangeError);
  assert.throws(() => outerPlanetAtJD('mars', 'x', A.KALI_JD, A.UJJAIN_LON, { layer: 'M', reading: 'a' }), TypeError);
});

test('JD convenience matches the ahargana path; Mercury/Venus engine output is untouched', () => {
  const jd = A.jdFromCalendar(1500, 3, 21);
  const viaJD = outerPlanetAtJD('jupiter', jd, A.KALI_JD, A.UJJAIN_LON, { layer: 'M', reading: 'a' });
  assert.equal(viaJD.meanExact, false); // fractional ahargana
  assert.ok(viaJD.P_deg >= 0 && viaJD.P_deg < 360);
  // nilakanthaFull (Mercury/Venus) is unaffected by importing the new modules
  const v = nilakanthaFull('venus', 1680548);
  assert.ok(Number.isFinite(v.lon ?? v.longitude ?? v.P ?? Object.values(v)[0]));
});

// ------------------------------------------------------------------ Sprint 2 R2 additions
test('R2: latitude() requires a finite positive Number hypotenuse and a finite angle', () => {
  const ok = latitude('mars', 100, 3500, 'H1');
  assert.ok(Number.isFinite(ok.lat_deg));
  for (const h of [Infinity, -Infinity, NaN, '3500', 0, -1, null, undefined]) assert.throws(() => latitude('mars', 100, h, 'H1'), `hyp ${String(h)}`);
  for (const a of [Infinity, NaN, '100', null, undefined]) assert.throws(() => latitude('mars', a, 3500, 'H1'), TypeError);
  assert.throws(() => latitude('mars', 100, Infinity, 'M'), TypeError);
  assert.throws(() => latitude('mars', 100, 3500, 'H2'), RangeError);
});

test('R2: huge finite angular inputs give finite results equal to the reduced inputs (modern layer)', () => {
  const big = Number.MAX_VALUE, r = big % 360;
  const a = fourStep('mars', big, 127, 74, { layer: 'M', reading: 'a' }), b = fourStep('mars', r, 127, 74, { layer: 'M', reading: 'a' });
  assert.ok(Number.isFinite(a.P_deg)); assert.equal(a.P_deg, b.P_deg);
  assert.ok(Number.isFinite(latitude('saturn', big, 3600, 'M').lat_deg));
});

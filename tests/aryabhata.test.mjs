import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import * as R from '../site/engine/aryabhata.js';
import { jdFromCalendar } from '../site/engine/astronomy.js';

const nasa = JSON.parse(readFileSync(new URL('../sources/eclipses/nasa_lunar_490_510.json', import.meta.url), 'utf8')).eclipses
  .map(([d, t, dT, type, umag]) => { const [y, m, dd] = d.split('-').map(Number); const [h, mi, s] = t.split(':').map(Number);
    return { d, type, umag, jdUT: jdFromCalendar(y, m, dd + (h + mi / 60 + s / 3600) / 24) - dT / 86400 }; });
const umbral = nasa.filter((e) => e.type !== 'N');

test('mean positions at Kali 3600 (21 March 499) equal Shukla\'s table: Sun 0, Moon 280;48, apogee 35;42, node 352;12', () => {
  const A = 3600 * R.AR_CIVIL_DAYS / 4320000;
  assert.ok(Math.abs(R.arMean('sun', A)) < 1e-6);
  assert.ok(Math.abs(R.arMean('moon', A) - (280 + 48 / 60)) < 1e-6);
  assert.ok(Math.abs(R.arMean('moonApogee', A) - (35 + 42 / 60)) < 1e-6);
  assert.ok(Math.abs(R.arMean('moonNode', A) - (352 + 12 / 60)) < 1e-6);
  assert.equal(R.AR_EARTH_ROTATIONS - R.AR_REVOLUTIONS.sun, R.AR_CIVIL_DAYS);
});

test('Gola 39-40: shadow length 143,620 yojanas; shadow diameter at mean Moon distance about 799 yojanas', () => {
  const s = R.shadow(R.AR_DISTANCE.sun, R.AR_DISTANCE.moon);
  assert.ok(Math.abs(s.length - 143620.3125) < 1e-6);
  assert.ok(Math.abs(s.diameterAtMoon - 798.67) < 0.01);
});

test('490-510 CE: every umbral eclipse in NASA\'s catalogue is predicted, with the right kind (total/partial)', () => {
  const pred = R.arEclipsesBetween(jdFromCalendar(490, 1, 1), jdFromCalendar(511, 1, 1));
  for (const e of umbral) {
    const p = pred.find((q) => Math.abs(q.jdUT - e.jdUT) < 1);
    assert.ok(p, `missed ${e.d}`);
    assert.equal(p.total, e.type === 'T', `type ${e.d}`);
  }
  const extra = pred.filter((q) => !umbral.some((e) => Math.abs(q.jdUT - e.jdUT) < 1));
  assert.equal(extra.length, 1); // 501 Jul 16: NASA penumbral with umbral magnitude -0.10, a near miss
  assert.ok(nasa.some((e) => e.d === '0501-07-16' && Math.abs(extra[0].jdUT - e.jdUT) < 1));
});

test('490-510 CE: time of mid-eclipse within 1 hour of NASA for every eclipse', () => {
  const pred = R.arEclipsesBetween(jdFromCalendar(490, 1, 1), jdFromCalendar(511, 1, 1));
  for (const e of umbral) { const p = pred.find((q) => Math.abs(q.jdUT - e.jdUT) < 1); assert.ok(Math.abs(p.jdUT - e.jdUT) * 24 < 1, e.d); }
});

// ---------------- other centuries and solar eclipses
const loadWin = (rows) => rows.map(([d, t, dT, type, umag]) => { const [y, m, dd] = d.split('-').map(Number); const [h, mi, s] = t.split(':').map(Number); return { d, type, umag, jdUT: jdFromCalendar(y, m, dd + (h + mi / 60 + s / 3600) / 24) - dT / 86400 }; });
export function scoreLunar(rows, y1, y2) {
  const ecl = loadWin(rows).filter((e) => e.type !== 'N');
  const pred = R.arEclipsesBetween(jdFromCalendar(y1, 1, 1), jdFromCalendar(y2 + 1, 1, 1));
  let hit = 0, type = 0; const err = [];
  for (const e of ecl) { const p = pred.find((q) => Math.abs(q.jdUT - e.jdUT) < 1); if (p) { hit++; if (p.total === (e.type === 'T')) type++; err.push((p.jdUT - e.jdUT) * 24); } }
  return { n: ecl.length, hit, type, falseAlarms: pred.filter((q) => !ecl.some((e) => Math.abs(q.jdUT - e.jdUT) < 1)).length, rms: Math.sqrt(err.reduce((a, b) => a + b * b, 0) / err.length) };
}
test('away from 500 CE the predictions get worse: timing RMS grows from 15 min to 1.6-2.7 h', () => {
  const W = JSON.parse(readFileSync(new URL('../sources/eclipses/nasa_lunar_other.json', import.meta.url), 'utf8')).windows;
  const s499 = scoreLunar(JSON.parse(readFileSync(new URL('../sources/eclipses/nasa_lunar_490_510.json', import.meta.url), 'utf8')).eclipses, 490, 510);
  const s1 = scoreLunar(W['0001-0020'], 1, 20), s1000 = scoreLunar(W['1001-1020'], 1001, 1020), s1500 = scoreLunar(W['1501-1520'], 1501, 1520);
  assert.ok(s499.rms < 0.3);
  for (const s of [s1, s1000, s1500]) assert.ok(s.rms > 1.4 && s.rms < 3, String(s.rms));
  assert.ok(s1500.type < s1500.n / 2); // by 1500 total/partial is wrong more often than right
});

test('solar eclipses 490-510: 50 of 51 NASA eclipses found, central vs partial right for 49, timing RMS under 20 min', () => {
  const n = JSON.parse(readFileSync(new URL('../sources/eclipses/nasa_solar_490_510.json', import.meta.url), 'utf8')).eclipses
    .map(([d, t, dT, type, g]) => { const [y, m, dd] = d.split('-').map(Number); const [h, mi, s] = t.split(':').map(Number); return { d, type, g, jdUT: jdFromCalendar(y, m, dd + (h + mi / 60 + s / 3600) / 24) - dT / 86400 }; });
  const pred = R.arSolarEclipsesBetween(jdFromCalendar(490, 1, 1), jdFromCalendar(511, 1, 1));
  const matched = n.map((e) => [e, pred.find((q) => Math.abs(q.jdUT - e.jdUT) < 1)]).filter(([, p]) => p);
  assert.equal(matched.length, 50); // the miss: 499 Mar 27, magnitude 0.016, a graze at the pole
  assert.equal(matched.filter(([e, p]) => p.central === (e.type !== 'P')).length, 49);
  const err = matched.map(([e, p]) => (p.jdUT - e.jdUT) * 24);
  assert.ok(Math.sqrt(err.reduce((a, b) => a + b * b, 0) / err.length) < 0.33);
});

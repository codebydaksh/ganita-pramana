import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as A from '../site/engine/astronomy.js';

// JPL Horizons (DE441), geocentric apparent ecliptic longitude of date (QUANTITIES=31),
// requested 2026-12-06 at the UT instants below; dt = Horizons' own TDB-UT (QUANTITIES=30), seconds.
// Rows reproduced in sources/astronomy/horizons.yaml with the exact query strings.
const HORIZONS = {
  588465.5: { label: '3102 BCE Feb 18 0h UT (Kali epoch day)', dt: 76407.615373, sun: 304.6997991, moon: 316.3233820, mercury: 289.9525164, venus: 317.4581700, mars: 301.1618054, jupiter: 317.6398904, saturn: 276.6128875 },
  990557.5: { label: '2001 BCE Jan 1 0h UT', dt: 46099.991142, sun: 264.5528487, moon: 306.3291073, mercury: 249.1117308, venus: 222.4702594, mars: 29.8926431, jupiter: 261.0868823, saturn: 75.4628703 },
  1721424.5: { label: '1 CE Jan 2 0h UT', dt: 10470.897325, sun: 280.4021558, moon: 147.8181316, mercury: 286.2047762, venus: 326.2837875, mars: 11.5261266, jupiter: 189.1925905, saturn: 71.2426478 },
  2299160.5: { label: '1582 Oct 15 0h UT', dt: 138.856894, sun: 201.2332364, moon: 65.3474700, mercury: 195.4579681, venus: 167.1335136, mars: 106.1904132, jupiter: 312.3159624, saturn: 334.6482513 },
  2451545: { label: '2000 Jan 1 12h UT', dt: 64.183903, sun: 280.3689092, moon: 223.3237860, mercury: 271.8892699, venus: 241.5657794, mars: 327.9632921, jupiter: 25.2530736, saturn: 40.3956492 },
};

// Tolerances in arcseconds. Jupiter and Saturn follow JPL's own stated element errors
// (600" and 1000" heliocentric), scaled for geocentric viewing; the rest are what the code achieves.
const TOL_MODERN = { sun: 60, moon: 60, mercury: 60, venus: 60, mars: 120, jupiter: 900, saturn: 1500 };
const TOL_ANCIENT = { sun: 400, moon: 900, mercury: 400, venus: 400, mars: 400, jupiter: 900, saturn: 1500 };

for (const [jd, h] of Object.entries(HORIZONS)) {
  test(`modern positions vs Horizons: ${h.label}`, () => {
    const tt = Number(jd) + h.dt / 86400;
    const sky = A.modernSky(tt);
    const tol = Number(jd) > 2000000 ? TOL_MODERN : TOL_ANCIENT;
    for (const b of A.MODERN_BODIES) {
      const err = Math.abs(A.angDiff(sky[b].lon, h[b])) * 3600;
      assert.ok(err <= tol[b], `${b}: ${err.toFixed(0)}" > ${tol[b]}"`);
    }
  });
}

test('delta T model vs Horizons', () => {
  const lim = { 588465.5: 2000, 990557.5: 1000, 1721424.5: 200, 2299160.5: 15, 2451545: 1 };
  for (const [jd, h] of Object.entries(HORIZONS)) {
    const d = Math.abs(A.deltaT(A.decimalYear(Number(jd))) - h.dt);
    assert.ok(d <= lim[jd], `${jd}: ${d.toFixed(0)} s`);
  }
});

test('calendar: Kali epoch, J2000, Gregorian switch, round trips', () => {
  assert.equal(A.jdFromCalendar(-3101, 2, 18), 588465.5);
  assert.equal(A.KALI_JD, 588465.5);
  assert.equal(A.jdFromCalendar(2000, 1, 1.5), 2451545.0);
  assert.equal(A.jdFromCalendar(1582, 10, 15), 2299160.5);
  assert.equal(A.jdFromCalendar(1582, 10, 4), 2299159.5); // the next day, Julian
  for (const jd of [0.5, 588465.5, 1721424.5, 2299159.5, 2299160.5, 2460000.25]) {
    const { y, m, d } = A.calendarFromJD(jd);
    assert.ok(Math.abs(A.jdFromCalendar(y, m, d) - jd) < 1e-9);
  }
  assert.equal(A.yearLabel(-3101), '3102 BCE');
});

test('SS: mean longitudes at the Kali epoch are derived, not typed in', () => {
  assert.equal(A.MAHAYUGAS_TO_KALI, 452.75);
  for (const b of ['sun', 'moon', 'mars', 'mercurySighra', 'jupiter', 'venusSighra', 'saturn']) assert.equal(A.ssEpochLongitude(b), 0);
  assert.equal(A.ssEpochLongitude('moonApogee'), 90);
  assert.equal(A.ssEpochLongitude('moonNode'), 180);
});

test('SS: civil days = asterism risings - solar revolutions; lunar days check', () => {
  assert.equal(A.SS_SIDEREAL_DAYS - A.SS_REVOLUTIONS.sun, A.SS_CIVIL_DAYS);
  const synodic = A.SS_REVOLUTIONS.moon - A.SS_REVOLUTIONS.sun; // 53,433,336
  assert.equal(synodic, 53433336);
  assert.equal(synodic * 30, 1603000080); // lunar days in a Mahayuga, SS 1.37
});

test('SS: a whole Mahayuga returns every body to its epoch longitude', () => {
  for (const b of A.SS_BODIES_FOR_SKY) {
    const d = Math.abs(A.angDiff(A.ssMeanLongitude(b, A.SS_CIVIL_DAYS), A.ssEpochLongitude(b)));
    assert.ok(d < 1e-9, b);
  }
});

test('Aryabhata: 3600 years of Kali elapsed falls in 499 CE (Aryabhatiya 3.10)', () => {
  const yearDays = A.SS_CIVIL_DAYS / A.SS_REVOLUTIONS.sun;
  const jdUT = A.KALI_JD - A.UJJAIN_LON / 360 + 3600 * yearDays;
  const { y, m } = A.calendarFromJD(jdUT);
  assert.equal(y, 499);
  assert.equal(m, 3);
  assert.ok(A.ssMeanLongitude('sun', 3600 * yearDays) < 1e-6);
});

test('ayanamsha: Lahiri reproduces its 1956 definition', () => {
  const v = A.lahiri(2435553.5, 'true');
  assert.ok(Math.abs(v - (23 + 15 / 60)) < 1e-9);
  const j2000 = A.lahiri(2451545.0, 'mean');
  assert.ok(j2000 > 23.8 && j2000 < 23.9);
});

test('Kali epoch sky (Horizons): no exact conjunction; planets within about 41 degrees', () => {
  const h = HORIZONS[588465.5];
  const s = A.spread([h.sun, h.moon, h.mercury, h.venus, h.mars, h.jupiter, h.saturn]);
  assert.ok(s > 40 && s < 42, String(s));
  const engine = A.modernSky(588465.5 + h.dt / 86400);
  const s2 = A.spread(A.MODERN_BODIES.map((b) => engine[b].lon));
  assert.ok(Math.abs(s2 - s) < 0.5);
});

// ---------------- module 8: SS true positions
test('SS sine table: within 1 minute of 3438 sin at every entry', () => {
  A.SS_SINES.forEach((v, i) => assert.ok(Math.abs(v - 3438 * Math.sin(i * 3.75 * Math.PI / 180)) < 1, String(i)));
  assert.equal(A.ssSin(90), 3438); assert.equal(A.ssSin(270), -3438);
  for (const x of [0, 10, 33.3, 77, 89]) assert.ok(Math.abs(A.ssSin(A.ssArcsin(A.ssSin(x)) ) - A.ssSin(x)) < 1e-9);
});

test('SS apsides at the Kali epoch match the textbook values (Sun 77 deg, Mercury 220 deg)', () => {
  assert.ok(Math.abs(A.ssApsis('sun', 0) - 77.13) < 0.01);
  assert.ok(Math.abs(A.ssApsis('mercury', 0) - 220.32) < 0.01);
  assert.equal(A.ssApsis('moon', 0), 90);
});

test('SS manda: no correction at the apsis; maximum Sun equation about 2 deg 10 min', () => {
  const A0 = 0; const ap = A.ssApsis('sun', A0);
  assert.ok(Math.abs(A.mandaPhala('sun', ap, A0)) < 1e-9);
  const max = Math.abs(A.mandaPhala('sun', ap + 90, A0));
  assert.ok(Math.abs(max - (2 + 10.5 / 60)) < 0.05, String(max));
});

test('SS sighra: zero at conjunction and opposition, Venus can reach about 47 deg', () => {
  assert.ok(Math.abs(A.sighraPhala('mars', 100, 100)) < 1e-9);
  assert.ok(Math.abs(A.sighraPhala('mars', 100, 280)) < 1e-6);
  let best = 0; for (let k = 0; k < 180; k += 0.5) best = Math.max(best, A.sighraPhala('venus', 0, k));
  assert.ok(best > 45 && best < 48, String(best));
});

test('SS true positions vs the real sky (Lahiri frame) at Aryabhata\'s epoch, 21 March 499 CE: all within 5 deg', () => {
  const jdUT = A.jdFromCalendar(499, 3, 21), tt = A.jdTTfromUT(jdUT), Ah = A.ahargana(jdUT);
  const sky = A.modernSky(tt, { frame: 'sidereal' });
  for (const b of A.MODERN_BODIES) {
    const d = Math.abs(A.angDiff(A.ssTrue(b, Ah).lon, sky[b].lon));
    assert.ok(d < 5, `${b} ${d.toFixed(2)}`);
  }
});

test('frame-free dating: Venus, Jupiter, Saturn (measured from the Sun) fit best between 500 and 1200 CE', () => {
  const err = (y0, b) => { let e = 0; for (let k = 0; k < 40; k++) { const jd = A.jdFromCalendar(y0, 1, 1) + k * 913.1 + 17.3, Ah = A.ahargana(jd), sky = A.modernSky(A.jdTTfromUT(jd)), sun = A.ssTrue('sun', Ah).lon; e += Math.abs(A.angDiff(A.ssTrue(b, Ah).lon - sun, sky[b].lon - sky.sun.lon)); } return e / 40; };
  for (const b of ['venus', 'jupiter', 'saturn']) {
    let best = null; for (let y = -1000; y <= 2000; y += 100) { const e = err(y, b); if (!best || e < best.e) best = { y, e }; }
    assert.ok(best.y >= 500 && best.y <= 1200, `${b} best ${best.y}`);
  }
});

test('eras: Chaitra and Kartika new moons 2024-2026, Vikram Samvat and Shaka years', () => {
  // published new-moon instants (UT): 2024-04-08 18:21, 2025-03-29 10:58, 2026-03-19 01:23; 2024-11-01 12:47, 2025-10-21 12:25
  const near = (jdTT, y, m, d, h, mi) => Math.abs(jdTT - A.jdFromCalendar(y, m, d + (h + mi / 60) / 24)) < 0.05;
  assert.ok(near(A.lunarNewYear(2024), 2024, 4, 8, 18, 21));
  assert.ok(near(A.lunarNewYear(2025), 2025, 3, 29, 10, 58));
  assert.ok(near(A.lunarNewYear(2026), 2026, 3, 19, 1, 23));
  assert.ok(near(A.lunarNewYear(2024, 'kartika'), 2024, 11, 1, 12, 47));
  assert.ok(near(A.lunarNewYear(2025, 'kartika'), 2025, 10, 21, 12, 25));
  const e = A.eras(A.jdFromCalendar(2026, 12, 6));
  assert.deepEqual([e.vikramChaitradi, e.shaka, e.vikramKartikadi, e.nationalSaka, e.kaliCurrent], [2083, 1948, 2083, 1948, 5128]);
  const f = A.eras(A.jdFromCalendar(2026, 3, 1));
  assert.deepEqual([f.vikramChaitradi, f.shaka, f.nationalSaka], [2082, 1947, 1947]);
});

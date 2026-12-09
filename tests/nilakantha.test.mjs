import { test } from 'node:test';
import assert from 'node:assert/strict';
import { decode } from '../site/engine/bhutasankhya.js';
import * as N from '../site/engine/nilakantha.js';

// Tantrasangraha 1.15-19, Sarma 1977 pp. 9-10, read from the page images; segmentation ours.
const VERSES = {
  sun: [['rada', 'arnava'], 10000], // 'ayutaghna-radarnavah': 432 x 10000
  moon: [['kha', 'ashvi', 'deva', 'ishu', 'sapta', 'adri', 'shara']],
  mars: [['veda', 'anga', 'ahi', 'rasa', 'anka', 'ashvi', 'kara']],
  mercury: [['naaga', 'veda', 'kha', 'sapta', 'rama', 'anka', 'svara', 'bhu']],
  jupiter: [['vyoma', 'ashta', 'rupa', 'veda', 'anga', 'pavaka']],
  venus: [['ashta', 'anga', 'dasra', 'netra', 'ashvi', 'kha', 'adri']],
  saturn: [['bhaskara', 'anga', 'rasa', 'indra']],
  moonApogee: [['netra', 'arka', 'ashta', 'ahi', 'veda']],
  moonNode: [['kha', 'kha', 'rama', 'rada', 'ashvi']],
};

test('TS 1.15-18: word-numerals decode to the revolution numbers used', () => {
  for (const [b, [w, mult = 1]] of Object.entries(VERSES)) assert.equal(decode(w) * mult, N.TS_REVOLUTIONS[b], b);
  assert.equal(decode(['kha', 'kha', 'aksha', 'atyashti', 'go', 'sapta', 'svara', 'ishu', 'shashi']), N.TS_CIVIL_DAYS); // 1.19 'khakhakshatyashti' (R-S 2011 p. 26)
});

test('TS revolutions give sidereal periods within 0.01% of modern values (Mercury 87.969 d, Venus 224.701 d)', () => {
  const yearDays = N.TS_CIVIL_DAYS / N.TS_REVOLUTIONS.sun;
  const period = (b) => N.TS_CIVIL_DAYS / N.TS_REVOLUTIONS[b];
  assert.ok(Math.abs(period('mercury') - 87.9691) / 87.9691 < 1e-4);
  assert.ok(Math.abs(period('venus') - 224.7008) / 224.7008 < 1e-4);
  assert.ok(Math.abs(yearDays - 365.2564) < 0.003);
});

test('TS 2.71-72 and 2.77-78: sighra radius 31/80 and 59/80 of the Sun\'s orbit, the planets\' mean distances in AU', () => {
  assert.ok(Math.abs(31 / 80 - 0.38710) < 0.001);
  assert.ok(Math.abs(59 / 80 - 0.72333) < 0.015);
});

test('Nilakantha\'s longitudes vs the traditional scheme, same mean values, 1450-2000: about equally accurate', () => {
  for (const b of ['mercury', 'venus']) {
    const c = N.compare(b, [1450, 1500, 1550, 1950, 2000]);
    assert.ok(c.nkRms < 3.5 && c.ssRms < 3.5);
    assert.ok(Math.abs(c.nkRms - c.ssRms) < 0.6, `${b} ${c.nkRms} ${c.ssRms}`);
  }
});

import * as A from '../site/engine/astronomy.js';
const runFull = (b, y0) => { const el = [], eb = [], real = [];
  for (let k = 0; k < 60; k++) { const jd = A.jdFromCalendar(y0, 1, 1) + k * 6.1, tt = A.jdTTfromUT(jd), Ah = N.tsAhargana(jd, A.KALI_JD, A.UJJAIN_LON);
    const r = N.nilakanthaFull(b, Ah), g = A.geocentric(b, tt); el.push(A.angDiff(r.lon, A.norm360(g.lon - A.lahiri(tt, 'true')))); eb.push(r.lat - g.lat); real.push(g.lat); }
  const rms = (a) => Math.sqrt(a.reduce((s, x) => s + x * x, 0) / a.length); return { lon: rms(el), lat: rms(eb), realLat: rms(real) }; };

test('TS 1.40 and 7.5-6: apsides, nodes and greatest latitudes decode from the words', () => {
  assert.equal(decode(['svara', 'ravi']), 127); // svara-ravayah: Mars 127
  assert.equal(decode(['kha', 'akrti']), 220); // kha-akrtayah: Mercury 220
  assert.equal(decode(['dvi', 'naga', 'bhu']), 172); // dvi-naga-bhuvah: Jupiter 172
  assert.equal(decode(['abhra', 'jina']), 240); // abhra-jinah: Saturn 240
  assert.equal(decode(['vasu', 'turaga']), 78); // vasu-turagah: Sun 78
});

test("Nilakantha's own system, 1450-1550: Mercury and Venus within 3 deg (RMS) in longitude, latitude within 0.8 deg", () => {
  for (const b of ['mercury', 'venus']) for (const y of [1450, 1500, 1550]) {
    const r = runFull(b, y);
    assert.ok(r.lon < 3, `${b} ${y} lon ${r.lon}`);
    assert.ok(r.lat < 0.8 && r.lat < r.realLat / 2, `${b} ${y} lat ${r.lat}`);
  }
});

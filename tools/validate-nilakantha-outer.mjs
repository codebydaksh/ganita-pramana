// Validation of Nilakantha's outer-planet model (site/engine/nilakantha-outer.js) against a MODERN REFERENCE.
// Run from the repository root:  node tools/validate-nilakantha-outer.mjs
//
// Reference: the JPL approximate Keplerian elements in site/engine/astronomy.js (geocentric apparent ecliptic longitude
// and latitude of date), NOT JPL Horizons ephemerides. Sidereal longitudes subtract the true Lahiri ayanamsa.
// Nothing here adjusts any parameter: the historical constants are used as read from the source.
// All maxima below are SAMPLED maxima over the stated dates; they are not bounds for other dates.
import { pathToFileURL } from 'node:url';
import { OUTER_BODIES, outerPlanet } from '../site/engine/nilakantha-outer.js';
import { tsAhargana } from '../site/engine/nilakantha.js';
import { geocentric, lahiri, jdFromCalendar, jdTTfromUT, KALI_JD, UJJAIN_LON } from '../site/engine/astronomy.js';

const YEARS = [1450, 1500, 1550];
const N = 120, STEP = 6.1; // 120 dates, 6.1 days apart: 725.9 days (about two years) from 1 January of each year
const VARIANTS = [['H1', 'a'], ['H1', 'b'], ['M', 'a'], ['M', 'b']];

/** Signed angular difference x - y in (-180, 180] degrees: the wrap-around rule used for every longitude difference. */
export const wrap = (x, y) => { const d = ((((x - y) % 360) + 540) % 360) - 180; return d === -180 ? 180 : d; };
const rms = (v) => Math.sqrt(v.reduce((s, x) => s + x * x, 0) / v.length);
const maxAbs = (v) => Math.max(...v.map(Math.abs));
const mean = (v) => v.reduce((s, x) => s + x, 0) / v.length;
const f = (x, n = 4) => x.toFixed(n);

/** One sample: historical results for the four variants and the modern reference. */
export function sample(body, jdUT) {
  const tt = jdTTfromUT(jdUT), A = tsAhargana(jdUT, KALI_JD, UJJAIN_LON);
  const g = geocentric(body, tt);
  const out = { jdUT, A, refLon: ((g.lon - lahiri(tt, 'true')) % 360 + 360) % 360, refLat: g.lat };
  for (const [layer, reading] of VARIANTS) out[layer + reading] = outerPlanet(body, A, { layer, reading });
  return out;
}

export function run() {
  const lines = [];
  const say = (s) => lines.push(s);
  say('Validation of nilakantha-outer.js (Sprint 2 R2). Sampled statistics only; maxima are not universal bounds.');
  say(`Dates: ${N} dates from 1 January of ${YEARS.join(', ')}, every ${STEP} days (span ${f((N - 1) * STEP, 1)} days), at 00:00 UT.`);
  say('Calendar: Julian before 1582-10-15 (astronomy.js jdFromCalendar, "auto"). Time scale: UT for the ahargana;');
  say('  TT = UT + Delta T (astronomy.js jdTTfromUT) for the reference. Ahargana: TS convention of nilakantha.js (Kali epoch');
  say('  JD 588465.5, day counted from sunrise at Lanka, Ujjain meridian 75 deg 46 min E).');
  say('Reference: JPL approximate Keplerian elements (astronomy.js geocentric: apparent ecliptic of date, light time,');
  say('  aberration, nutation), NOT Horizons. Sidereal: minus true Lahiri ayanamsa. Model frame: Nilakantha\'s sidereal');
  say('  longitudes and latitudes from the ecliptic; the two frames are assumed to agree up to a slowly varying offset.');
  say('Wrap-around: every longitude difference is reduced to (-180, 180] deg before squaring.');
  say('Frame-independent checks: (F1) longitude error with its window mean removed (insensitive to any constant');
  say('  frame or ayanamsa offset; the mean is reported separately); (F2) error of the motion over one 6.1-day step;');
  say('  (F3) latitude error (independent of the longitude origin); (F4) direct separation of readings a and b and of');
  say('  layers H1 and M (same frame on both sides). All angles in degrees.');
  for (const body of OUTER_BODIES) for (const y0 of YEARS) {
    const S = [];
    for (let k = 0; k < N; k++) S.push(sample(body, jdFromCalendar(y0, 1, 1) + STEP * k));
    say('');
    say(`${body} ${y0}`);
    for (const [layer, reading] of VARIANTS) {
      const key = layer + reading;
      const lon = S.map((s) => wrap(s[key].P_deg, s.refLon));
      const lat = S.map((s) => s[key].latitude.lat_deg - s.refLat);
      const m = mean(lon), centred = lon.map((x) => x - m);
      const motion = S.slice(1).map((s, k) => wrap(s[key].P_deg, S[k][key].P_deg) - wrap(s.refLon, S[k].refLon));
      say(`  ${key}: lon err RMS ${f(rms(lon))} max ${f(maxAbs(lon))} mean ${f(m)} | F1 centred RMS ${f(rms(centred))} max ${f(maxAbs(centred))}` +
        ` | F2 step-motion err RMS ${f(rms(motion))} max ${f(maxAbs(motion))} | F3 lat err RMS ${f(rms(lat))} max ${f(maxAbs(lat))}`);
    }
    const sep = (k1, k2, fn) => S.map((s) => fn(s[k1], s[k2]));
    const dLon = (x, y) => wrap(x.P_deg, y.P_deg), dLat = (x, y) => x.latitude.lat_deg - y.latitude.lat_deg;
    for (const [k1, k2] of [['H1a', 'H1b'], ['Ma', 'Mb'], ['H1a', 'Ma'], ['H1b', 'Mb']]) {
      const lo = sep(k1, k2, dLon), la = sep(k1, k2, dLat);
      say(`  F4 ${k1}-${k2}: lon RMS ${f(rms(lo), 5)} max ${f(maxAbs(lo), 5)} | lat RMS ${f(rms(la), 5)} max ${f(maxAbs(la), 5)}`);
    }
  }
  return lines;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  for (const l of run()) console.log(l);
}

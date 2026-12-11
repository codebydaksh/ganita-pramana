// Module 10: Nilakantha's revised model for Mercury and Venus (Tantrasangraha 2.68b-79, 1500 CE),
// compared with the traditional Surya Siddhanta model and with the real sky.
// To test the geometry alone, both models are fed the same, correct, mean longitudes (from JPL elements);
// only the way the corrections are combined differs.
// Text: K. V. Sarma (ed.), Tantrasangraha of Nilakantha Somayaji with Yuktidipika and Laghuvivrti,
// Hoshiarpur, 1977, pp. 173-179 (verse numbers as printed there).
import { JPL_ELEMENTS, norm360, angDiff, ssSin, ssArcsin, SS_RADIUS, SS_MANDA, SS_SIGHRA, geocentric } from './astronomy.js';

const R = SS_RADIUS;
const ssCos = (x) => ssSin(x + 90);

// TS 1.15-19: revolutions in a mahayuga (word-numerals decoded in tests/nilakantha.test.mjs)
export const TS_REVOLUTIONS = { sun: 4320000, moon: 57753320, mars: 2296864, mercury: 17937048, jupiter: 364180, venus: 7022268, saturn: 146612, moonApogee: 488122, moonNode: 232300 };
export const TS_CIVIL_DAYS = 1577917500; // 1.19 'khakhakshatyashti...' (aksha = 5); Ramasubramanian-Sriram 2011, p. 27

// Mean elements from JPL (J2000 frame, degrees) at Julian centuries T: heliocentric mean longitude and
// perihelion of a planet, and the mean Sun (= Earth's heliocentric mean longitude + 180).
export function meanElements(body, T) {
  const el = (b, i) => JPL_ELEMENTS[b].el[i] + JPL_ELEMENTS[b].rate[i] * T;
  // The Indian mandocca of a planet's own orbit is its aphelion (slowest point): perihelion + 180.
  return { L: norm360(el(body, 3)), peri: norm360(el(body, 4) + 180), sun: norm360(el('emb', 3) + 180) };
}

// TS 2.68b-69 (Mercury): manda results are the Rsine and Rcosine of the anomaly divided by 6.
// TS 2.75 (Venus): divided by 14 + (Rsine of the anomaly)/240.
const mandaDivisor = (body, k) => (body === 'mercury' ? 6 : 14 + Math.abs(ssSin(k)) / 240);
// TS 2.71 / 2.77: sighra multiplier 31 (Mercury) or 59 (Venus) minus 2 x Rsine/R, scaled by the manda
// hypotenuse / R; TS 2.72 / 2.78: the Rsine and Rcosine times that, divided by 80.
const SIGHRA_BASE = { mercury: 31, venus: 59 };

export function nilakantha(body, { L, peri, sun }) {
  // manda correction on the planet's own (heliocentric) mean longitude
  const km = L - peri, d = mandaDivisor(body, km);
  const bhuja = ssSin(km) / d, koti = ssCos(km) / d;
  const mandaKarna = Math.hypot(R + koti, bhuja); // 'aviseshita': one step, no iteration
  const sphutaMadhya = norm360(L - bhuja / 60); // 'dohphalam kevalam', in minutes, subtracted for anomaly 0-180
  // sighra correction applied to the mean Sun
  const ks = sphutaMadhya - sun;
  const guna = (SIGHRA_BASE[body] - 2 * Math.abs(ssSin(ks)) / R) * mandaKarna / R;
  const b = ssSin(ks) * guna / 80, c = ssCos(ks) * guna / 80;
  const karna = Math.hypot(R + c, b);
  const phala = ssArcsin(R * b / karna);
  return { lon: norm360(sun + phala), sphutaMadhya, mandaKarna, ratio: guna / 80, phala };
}

// The traditional (Surya Siddhanta) scheme with the same mean values: the 'mean planet' is the mean Sun,
// corrected for the planet's apsis; the planet's own mean motion sits in the sighrocca; four steps (SS 2.43-44).
export function traditional(body, { L, peri, sun }) {
  const ep = (pair, k) => pair[0] + (pair[1] - pair[0]) * Math.abs(ssSin(k)) / R;
  const manda = (x) => { const k = x - peri; return -ssArcsin(ssSin(k) * ep(SS_MANDA[body], k) / 360); };
  const sighra = (x) => { const k = L - x, p = ep(SS_SIGHRA[body], k); const b = ssSin(k) * p / 360, c = ssCos(k) * p / 360; return ssArcsin(R * b / Math.hypot(R + c, b)); };
  const M = sun, P1 = M + sighra(M) / 2, P2 = P1 + manda(P1) / 2, P3 = M + manda(P2);
  return { lon: norm360(P3 + sighra(P3)) };
}

// The real sky in the same (J2000, geometric) frame: JPL elements, no precession or aberration.
export function realLon(body, T) {
  const jd = 2451545 + T * 36525;
  const g = geocentric(body, jd); // apparent, of date
  return g.lon;
}

// Error statistics over many dates: compares both models with the apparent longitude of date, after
// moving the model longitudes (J2000 frame) to the equinox of date by general precession.
export function compare(body, years, step = 7.3) {
  const out = { nk: [], ss: [] };
  for (const y of years) for (let k = 0; k < 50; k++) {
    const T = (y - 2000) / 100 + (k * step) / 36525;
    const e = meanElements(body, T), shift = (5028.796195 * T + 1.1054348 * T * T) / 3600;
    const real = realLon(body, T);
    out.nk.push(angDiff(nilakantha(body, e).lon + shift, real));
    out.ss.push(angDiff(traditional(body, e).lon + shift, real));
  }
  const rms = (a) => Math.sqrt(a.reduce((s, x) => s + x * x, 0) / a.length);
  const max = (a) => Math.max(...a.map(Math.abs));
  return { nkRms: rms(out.nk), ssRms: rms(out.ss), nkMax: max(out.nk), ssMax: max(out.ss), samples: out };
}

// ---------------------------------------------------------------- Nilakantha's full system (his own numbers)
// TS 1.35-38a (Sarma p. 73): corrections (dhruvas) to the mean longitudes at the start of the Kali Yuga.
// Signs: all added, except Mercury's 36' (subtracted, 'shodhya vidah'). History: the signs were first chosen by testing
// against the sky in 1500 CE (a fit of signs); they were later confirmed, unchanged, against R-S Table 1.7 (p. 45).
// Mercury: the R-S English says 36 "seconds"; the Sanskrit (liptika) and Table 1.7 give minutes, used here.
// Moon's node: subtract the computed node from 360 deg, then add. Apart from that earlier choice of signs, nothing here
// was fitted; no further adjustment was made in Sprint 2.
export const TS_DHRUVA = { sun: 0, moon: 4 + 45 / 60 + 46 / 3600, moonApogee: 119 + 17 / 60 + 5 / 3600, mars: 347 + 47 / 60, mercury: -36 / 60, jupiter: 12 + 10 / 60, venus: 36 + 13 / 60, saturn: 347 + 20 / 60, moonNode: 202 + 20 / 60 };
// TS 1.40 (Sarma p. 77): apsides (mandocca) in degrees, fixed.
export const TS_MANDOCCA = { sun: 78, mars: 127, mercury: 220, jupiter: 172, venus: 80, saturn: 240 };
// TS 7.5-6 (Sarma pp. 321-322): nodes (degrees) and greatest latitudes (minutes), each 'times ten'.
export const TS_NODE = { mars: 40, mercury: 20, jupiter: 80, venus: 60, saturn: 100 };
export const TS_MAX_LAT = { mars: 90, mercury: 120, jupiter: 60, venus: 120, saturn: 120 };

const TS_EPOCH_OFFSET = 0.25; // the day counted from sunrise at Lanka (Aryabhata's convention)
export const tsAhargana = (jdUT, kaliJD, ujjainLon) => jdUT - (kaliJD + TS_EPOCH_OFFSET - ujjainLon / 360);
export function tsMean(body, A) {
  const rev = TS_REVOLUTIONS[body];
  const f = ((rev * A) / TS_CIVIL_DAYS) % 1;
  return norm360(360 * f + (TS_DHRUVA[body] ?? 0));
}

// Longitude and latitude of Mercury or Venus by Nilakantha's own numbers (sidereal, his zero point).
// Latitude, TS 7.4b-5: Rsine(manda-true planet - node) x greatest latitude / sighra hypotenuse.
export function nilakanthaFull(body, A) {
  const e = { L: tsMean(body, A), peri: TS_MANDOCCA[body], sun: tsMean('sun', A) };
  const r = nilakantha(body, e);
  // sighra hypotenuse in units of R, recomputed as in nilakantha()
  const ks = r.sphutaMadhya - e.sun, g = r.ratio, b = ssSin(ks) * g, c = ssCos(ks) * g;
  const karnaR = Math.hypot(R + c, b) / R;
  const latMin = (ssSin(r.sphutaMadhya - TS_NODE[body]) / R) * TS_MAX_LAT[body] / karnaR;
  return { lon: r.lon, lat: latMin / 60, sphutaMadhya: r.sphutaMadhya, karnaR };
}

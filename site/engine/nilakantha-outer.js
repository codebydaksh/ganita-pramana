// Nilakantha's true longitudes and latitudes of Mars, Jupiter and Saturn (Tantrasangraha 2.60-2.67 and 7.4b-7.6),
// following Ramasubramanian & Sriram 2011 (R-S). Separate from nilakantha.js, whose Mercury/Venus model is untouched.
//
// Arithmetic, by stage:
//   * mean longitudes for an INTEGER ahargana: exact rationals (BigInt), then converted to Number once;
//     for a fractional ahargana: the same formula in floating point (as tsMean in nilakantha.js);
//   * every later step (Rsines, ratios, hypotenuse square root, inverse sine) is floating point.
//   The four-step computation as a whole is therefore NOT exact rational arithmetic.
// Layers: 'H1' = TS table (R-S Table 2.1) with TS 2.2 interpolation and its reverse; 'M' = modern trigonometry.
// Step-3 manda radius (open textual question A3; both readings are kept, never chosen by fitting):
//   reading 'a': the variable radius uses |Rsin(P2 - mandocca)|  (anomaly of step 3, R-S p. 124 for the phala)
//   reading 'b': the variable radius uses |Rsin(theta0 - mandocca)| (as eqs. 2.171-2.172 and Appendix F write it)
// For Saturn the radius is constant (39/320) and both readings coincide.
// Units: angles in degrees (suffix _deg); Rsine-type quantities and hypotenuses in arcminutes of the trijya scale
// (suffix _min, R = 3438'); latitudes in degrees and arcminutes. Not formally verified.
import { TS_REVOLUTIONS, TS_CIVIL_DAYS, TS_DHRUVA, TS_MANDOCCA, TS_NODE, TS_MAX_LAT, tsAhargana } from './nilakantha.js';
import { sineLayer, TRIJYA, rat, ratAdd, ratToNumber } from './tantrasangraha-sine.js';

export const OUTER_BODIES = Object.freeze(['mars', 'jupiter', 'saturn']);
export const READINGS = Object.freeze(['a', 'b']);
export const LAYERS = Object.freeze(['H1', 'M']);
export const AHARGANA_RANGE = Object.freeze([0, 3_000_000]); // practical domain (about 3101 BCE to 5100 CE); not historical

// Table 1.7 (R-S p. 45) as exact rationals in degrees (rasi = 30 deg). Equal to TS_DHRUVA in nilakantha.js (tested).
export const DHRUVA_EXACT = Object.freeze({
  sun: rat(0), mars: rat(347 * 60 + 47, 60), jupiter: rat(12 * 60 + 10, 60), saturn: rat(347 * 60 + 20, 60),
});

// r0/R (TS 2.61-62; R-S eqs. 2.170-2.172) and rs/R (TS 2.63-65; R-S eqs. 2.182-2.184), s = |Rsin(kendra)|/R.
export const MANDA_RATIO = Object.freeze({ mars: (s) => (7 + s) / 39, jupiter: (s) => (7 + s) / 82, saturn: () => 39 / 320 });
export const SIGHRA_RATIO = Object.freeze({ mars: (s) => (53 - 2 * s) / 80, jupiter: (s) => (16 - s) / 80, saturn: (s) => (9 - s) / 80 });

const norm360 = (d) => ((d % 360) + 360) % 360;
function checkBody(body, list = OUTER_BODIES) { if (!list.includes(body)) throw new RangeError(`body must be one of ${list.join(', ')}, got ${String(body)}`); }
function checkAhargana(A) {
  if (typeof A !== 'number' || !Number.isFinite(A)) throw new TypeError('ahargana must be a finite number');
  if (A < AHARGANA_RANGE[0] || A > AHARGANA_RANGE[1]) throw new RangeError(`ahargana must lie in [${AHARGANA_RANGE.join(', ')}]`);
}

/** Exact mean longitude (degrees, as a rational in [0, 360)) for an integer ahargana A: 360 frac(rev A / civil) + dhruva. */
export function meanLongitudeExact(body, A) {
  checkBody(body, ['sun', ...OUTER_BODIES]);
  if (!Number.isSafeInteger(A)) throw new RangeError('exact mean longitude needs a safe-integer ahargana');
  checkAhargana(A);
  const rev = BigInt(TS_REVOLUTIONS[body]), civil = BigInt(TS_CIVIL_DAYS);
  const frac = rat((rev * BigInt(A)) % civil, civil); // frac(rev A / civil)
  const deg = ratAdd(rat(frac.num * 360n, frac.den), DHRUVA_EXACT[body]);
  const m = ((deg.num % (360n * deg.den)) + 360n * deg.den) % (360n * deg.den);
  return rat(m, deg.den);
}

/** Mean longitude in degrees: exact path for integer A (converted once), floating path otherwise. */
export function meanLongitude(body, A) {
  checkBody(body, ['sun', ...OUTER_BODIES]); checkAhargana(A);
  if (Number.isInteger(A)) return { deg: ratToNumber(meanLongitudeExact(body, A)), exact: true };
  return { deg: norm360(360 * (((TS_REVOLUTIONS[body] * A) / TS_CIVIL_DAYS) % 1) + TS_DHRUVA[body]), exact: false };
}

/**
 * The four-step procedure for given longitudes (degrees). Returns every intermediate quantity.
 * opts: { layer: 'H1' | 'M', reading: 'a' | 'b' } (both required).
 */
export function fourStep(body, theta0, mandocca, sighrocca, opts = {}) {
  checkBody(body);
  for (const [v, w] of [[theta0, 'theta0'], [mandocca, 'mandocca'], [sighrocca, 'sighrocca']]) {
    if (typeof v !== 'number' || !Number.isFinite(v)) throw new TypeError(`${w} must be a finite number of degrees`);
  }
  if (!LAYERS.includes(opts.layer)) throw new RangeError(`layer must be one of ${LAYERS.join(', ')}`);
  if (!READINGS.includes(opts.reading)) throw new RangeError(`reading must be 'a' or 'b' (step-3 manda radius; see A3)`);
  const L = sineLayer(opts.layer), R = TRIJYA;
  // reduce once, so that huge finite inputs stay finite and keep their offsets in the later sums
  theta0 = norm360(theta0); mandocca = norm360(mandocca); sighrocca = norm360(sighrocca);

  // manda: Rsin(theta_ms - x) relation, R-S eq. 2.169; the manda hypotenuse does not enter.
  const manda = (x, radiusArg) => {
    const kendra_deg = norm360(x - mandocca);
    const rsinKendra_min = L.rsin(kendra_deg);
    const radiusKendra_deg = norm360(radiusArg - mandocca);
    const ratio = MANDA_RATIO[body](Math.abs(L.rsin(radiusKendra_deg)) / R);
    const phala_min = ratio * rsinKendra_min; // dohphala
    return { kendra_deg, rsinKendra_min, radiusKendra_deg, ratio, phala_min, arc_deg: -L.arc(phala_min) };
  };
  // sighra: R sin(x - theta) = R * rs sin(sigma) / Ks, Ks built on the trijya R (R-S p. 124).
  const sighra = (x) => {
    const kendra_deg = norm360(x - sighrocca);
    const rsinKendra_min = L.rsin(kendra_deg), rcosKendra_min = L.rcos(kendra_deg);
    const ratio = SIGHRA_RATIO[body](Math.abs(rsinKendra_min) / R);
    const bhujaphala_min = ratio * rsinKendra_min, kotiphala_min = ratio * rcosKendra_min;
    const hypotenuse_min = Math.hypot(R + kotiphala_min, bhujaphala_min);
    const sinArg_min = R * bhujaphala_min / hypotenuse_min;
    return { kendra_deg, rsinKendra_min, rcosKendra_min, ratio, bhujaphala_min, kotiphala_min, hypotenuse_min, sinArg_min, arc_deg: -L.arc(sinArg_min) };
  };

  const step1 = manda(theta0, theta0);
  const P1_deg = norm360(theta0 + step1.arc_deg / 2);
  const step2 = sighra(P1_deg);
  const P2_deg = norm360(P1_deg + step2.arc_deg / 2);
  const step3 = manda(P2_deg, opts.reading === 'a' ? P2_deg : theta0);
  const P3_deg = norm360(theta0 + step3.arc_deg);
  const step4 = sighra(P3_deg);
  const P_deg = norm360(P3_deg + step4.arc_deg);
  return { body, layer: opts.layer, reading: opts.reading, theta0_deg: norm360(theta0), mandocca_deg: mandocca, sighrocca_deg: norm360(sighrocca),
    step1, P1_deg, step2, P2_deg, step3, P3_deg, step4, P_deg, finalHypotenuse_min: step4.hypotenuse_min };
}

/** Latitude, TS 7.4b-5 (R-S eq. 7.25): Rsin(manda-sphuta - node) x greatest latitude / final sighra hypotenuse. */
export function latitude(body, mandaSphuta_deg, finalHypotenuse_min, layer) {
  checkBody(body);
  if (typeof mandaSphuta_deg !== 'number' || !Number.isFinite(mandaSphuta_deg)) throw new TypeError('manda-sphuta must be a finite number of degrees');
  if (typeof finalHypotenuse_min !== 'number' || !Number.isFinite(finalHypotenuse_min)) throw new TypeError('final hypotenuse must be a finite number (minutes)');
  if (!(finalHypotenuse_min > 0)) throw new RangeError('final hypotenuse must be positive');
  const L = sineLayer(layer);
  const lat_min = L.rsin(norm360(mandaSphuta_deg - TS_NODE[body])) * TS_MAX_LAT[body] / finalHypotenuse_min;
  return { node_deg: TS_NODE[body], maxLat_min: TS_MAX_LAT[body], lat_min, lat_deg: lat_min / 60 };
}

/** Full computation for an ahargana A (days, TS convention of nilakantha.js). */
export function outerPlanet(body, A, opts = {}) {
  checkBody(body); checkAhargana(A);
  const mean = meanLongitude(body, A), sun = meanLongitude('sun', A);
  const r = fourStep(body, mean.deg, TS_MANDOCCA[body], sun.deg, opts);
  return { A, meanExact: mean.exact, ...r, latitude: latitude(body, r.P3_deg, r.finalHypotenuse_min, opts.layer) };
}

/** Both step-3 readings side by side, with the angular difference between their longitudes. */
export function outerBothReadings(body, A, { layer } = {}) {
  const a = outerPlanet(body, A, { layer, reading: 'a' }), b = outerPlanet(body, A, { layer, reading: 'b' });
  const d = ((a.P_deg - b.P_deg + 540) % 360) - 180;
  return { a, b, longitudeDifference_deg: d, latitudeDifference_deg: a.latitude.lat_deg - b.latitude.lat_deg };
}

/** Convenience: from a Julian Day (UT) with the Kali epoch and meridian used by nilakantha.js tests. */
export function outerPlanetAtJD(body, jdUT, kaliJD, meridianLon, opts) {
  for (const [v, w] of [[jdUT, 'jdUT'], [kaliJD, 'kaliJD'], [meridianLon, 'meridianLon']]) {
    if (typeof v !== 'number' || !Number.isFinite(v)) throw new TypeError(`${w} must be a finite number`);
  }
  return outerPlanet(body, tsAhargana(jdUT, kaliJD, meridianLon), opts);
}

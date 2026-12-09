// Astronomy core for Ganita Pramana (module 7).
//
// Two independent calculators that the later modules (Surya Siddhanta sky, eclipse predictor,
// Nilakantha orrery) compare against each other:
//   1. the Surya Siddhanta's mean motions, counted in civil days from the start of the Kali Yuga;
//   2. a modern reference: JPL "approximate positions" Keplerian elements (Table 2a/2b, valid
//      3000 BC to 3000 AD) for the planets, and the main terms of Meeus ch. 47 (ELP-2000/82) for
//      the Moon.
// Both are checked in tests/astronomy.test.mjs against JPL Horizons (DE441) output.
//
// Conventions
//   - Years are astronomical: 1 BCE = year 0, 3102 BCE = year -3101.
//   - Dates before 1582-10-15 are Julian calendar, after are Gregorian ('auto'), unless forced.
//   - jdUT is Universal Time; jdTT = jdUT + deltaT/86400. Planet theories take TT.
//   - Longitudes are in degrees, 0 <= x < 360.

const D2R = Math.PI / 180;
const R2D = 180 / Math.PI;
export const norm360 = (x) => ((x % 360) + 360) % 360;
const sind = (x) => Math.sin(x * D2R);
const cosd = (x) => Math.cos(x * D2R);

// ---------------------------------------------------------------- calendar

// Julian Day of a calendar date (Meeus, Astronomical Algorithms, ch. 7). d may be fractional.
export function jdFromCalendar(y, m, d, cal = 'auto') {
  const greg = cal === 'gregorian' || (cal === 'auto' && (y > 1582 || (y === 1582 && (m > 10 || (m === 10 && d >= 15)))));
  if (m <= 2) { y -= 1; m += 12; }
  let B = 0;
  if (greg) { const A = Math.floor(y / 100); B = 2 - A + Math.floor(A / 4); }
  return Math.floor(365.25 * (y + 4716)) + Math.floor(30.6001 * (m + 1)) + d + B - 1524.5;
}

// Inverse of jdFromCalendar. Returns { y, m, d } with fractional d.
export function calendarFromJD(jd, cal = 'auto') {
  const z = Math.floor(jd + 0.5);
  const f = jd + 0.5 - z;
  let A = z;
  if (cal === 'gregorian' || (cal === 'auto' && z >= 2299161)) {
    const alpha = Math.floor((z - 1867216.25) / 36524.25);
    A = z + 1 + alpha - Math.floor(alpha / 4);
  }
  const B = A + 1524;
  const C = Math.floor((B - 122.1) / 365.25);
  const D = Math.floor(365.25 * C);
  const E = Math.floor((B - D) / 30.6001);
  const d = B - D - Math.floor(30.6001 * E) + f;
  const m = E < 14 ? E - 1 : E - 13;
  const y = m > 2 ? C - 4716 : C - 4715;
  return { y, m, d };
}

export const yearLabel = (y) => (y <= 0 ? `${1 - y} BCE` : `${y} CE`);

// ---------------------------------------------------------------- delta T

// TT - UT in seconds: Espenak & Meeus polynomials (NASA Five Millennium Canon of Solar Eclipses, 2006).
// Outside -500..2150 the long-term parabola -20 + 32 u^2 (Morrison & Stephenson 2004) is used.
// Uncertainty grows to several hours before 1000 BCE; the tests compare with Horizons' own model.
export function deltaT(year) {
  const y = year;
  let u;
  if (y < -500) { u = (y - 1820) / 100; return -20 + 32 * u * u; }
  if (y < 500) { u = y / 100; return 10583.6 - 1014.41 * u + 33.78311 * u ** 2 - 5.952053 * u ** 3 - 0.1798452 * u ** 4 + 0.022174192 * u ** 5 + 0.0090316521 * u ** 6; }
  if (y < 1600) { u = (y - 1000) / 100; return 1574.2 - 556.01 * u + 71.23472 * u ** 2 + 0.319781 * u ** 3 - 0.8503463 * u ** 4 - 0.005050998 * u ** 5 + 0.0083572073 * u ** 6; }
  if (y < 1700) { const t = y - 1600; return 120 - 0.9808 * t - 0.01532 * t ** 2 + t ** 3 / 7129; }
  if (y < 1800) { const t = y - 1700; return 8.83 + 0.1603 * t - 0.0059285 * t ** 2 + 0.00013336 * t ** 3 - t ** 4 / 1174000; }
  if (y < 1860) { const t = y - 1800; return 13.72 - 0.332447 * t + 0.0068612 * t ** 2 + 0.0041116 * t ** 3 - 0.00037436 * t ** 4 + 0.0000121272 * t ** 5 - 0.0000001699 * t ** 6 + 0.000000000875 * t ** 7; }
  if (y < 1900) { const t = y - 1860; return 7.62 + 0.5737 * t - 0.251754 * t ** 2 + 0.01680668 * t ** 3 - 0.0004473624 * t ** 4 + t ** 5 / 233174; }
  if (y < 1920) { const t = y - 1900; return -2.79 + 1.494119 * t - 0.0598939 * t ** 2 + 0.0061966 * t ** 3 - 0.000197 * t ** 4; }
  if (y < 1941) { const t = y - 1920; return 21.20 + 0.84493 * t - 0.076100 * t ** 2 + 0.0020936 * t ** 3; }
  if (y < 1961) { const t = y - 1950; return 29.07 + 0.407 * t - t ** 2 / 233 + t ** 3 / 2547; }
  if (y < 1986) { const t = y - 1975; return 45.45 + 1.067 * t - t ** 2 / 260 - t ** 3 / 718; }
  if (y < 2005) { const t = y - 2000; return 63.86 + 0.3345 * t - 0.060374 * t ** 2 + 0.0017275 * t ** 3 + 0.000651814 * t ** 4 + 0.00002373599 * t ** 5; }
  if (y < 2050) { const t = y - 2000; return 62.92 + 0.32217 * t + 0.005589 * t ** 2; }
  if (y < 2150) return -20 + 32 * ((y - 1820) / 100) ** 2 - 0.5628 * (2150 - y);
  u = (y - 1820) / 100; return -20 + 32 * u * u;
}

export const decimalYear = (jd) => 2000 + (jd - 2451545.0) / 365.25;
export const jdTTfromUT = (jdUT) => jdUT + deltaT(decimalYear(jdUT)) / 86400;

// ---------------------------------------------------------------- Kali Yuga and the Surya Siddhanta

// Kali Yuga epoch: midnight beginning 18 February 3102 BCE (Julian), year -3101.
// Burgess (1860, note to SS 1.45-47) places it at midnight on the meridian of Ujjayini, between
// days 588,465 and 588,466 of the Julian Period. The SS day begins at midnight on that meridian.
export const KALI_JD = 588465.5;
export const UJJAIN_LON = 75 + 46 / 60; // degrees east; the SS prime meridian through Lanka and Ujjayini (approx.)

// Civil days elapsed since the Kali epoch, counted at the Ujjain meridian (local mean time).
// Integer part = the ahargana of the SS; fractional part = time since local midnight.
export const ahargana = (jdUT) => jdUT + UJJAIN_LON / 360 - KALI_JD;

// Surya Siddhanta 1.29-34 (Burgess translation): sidereal revolutions in a Mahayuga of 4,320,000 years.
// Mercury and Venus: the SS 'mean planet' moves with the Sun; their own heliocentric period is
// carried by the 'sighrocca' (conjunction). Moon's node moves backwards (negative here).
export const SS_REVOLUTIONS = {
  sun: 4320000,
  moon: 57753336,
  mars: 2296832,
  mercurySighra: 17937060,
  jupiter: 364220,
  venusSighra: 7022376,
  saturn: 146568,
  moonApogee: 488203,
  moonNode: -232238,
};
export const SS_CIVIL_DAYS = 1577917828; // SS 1.37
export const SS_SIDEREAL_DAYS = 1582237828; // SS 1.34 (risings of the asterisms) = civil days + solar revolutions

// Mahayugas elapsed from the end of creation to the start of the Kali Yuga (SS 1.45-47):
// 1,953,720,000 years to the end of the last Krita Yuga, plus Treta (1,296,000) and Dvapara (864,000).
export const MAHAYUGAS_TO_KALI = (1953720000 + 1296000 + 864000) / 4320000; // = 452.75

// Mean longitude at the Kali epoch, from whole revolutions over MAHAYUGAS_TO_KALI.
// Gives 0 for the planets, 90 for the Moon's apogee, 180 for the node: the textbook values,
// derived here rather than typed in.
export function ssEpochLongitude(body) {
  const rev = SS_REVOLUTIONS[body];
  // exact: rev * 452.75 = rev * 1811 / 4
  const num = BigInt(rev) * 1811n;
  const r = ((num % 4n) + 4n) % 4n; // quarter revolutions left over
  return norm360(Number(r) * 90);
}

// Mean (sidereal) longitude per the SS after A civil days from the Kali epoch.
// Uses exact integer arithmetic for the whole-day part so large A keeps full precision.
export function ssMeanLongitude(body, A) {
  const rev = SS_REVOLUTIONS[body];
  const whole = Math.floor(A);
  const frac = A - whole;
  const D = BigInt(SS_CIVIL_DAYS);
  const n = BigInt(rev) * BigInt(whole);
  const rem = ((n % D) + D) % D; // revolutions * days mod civil days
  const deg = (Number(rem) / SS_CIVIL_DAYS) * 360 + (rev * frac / SS_CIVIL_DAYS) * 360;
  return norm360(ssEpochLongitude(body) + deg);
}

export const SS_BODIES_FOR_SKY = ['sun', 'moon', 'mars', 'mercurySighra', 'jupiter', 'venusSighra', 'saturn', 'moonApogee', 'moonNode'];

// ---------------------------------------------------------------- precession, nutation, ayanamsha

// Mean obliquity (IAU 1980), degrees.
export const obliquity = (T) => 23.4392911 - (46.8150 * T + 0.00059 * T * T - 0.001813 * T ** 3) / 3600;

// Low-precision nutation in longitude (arcsec), Meeus ch. 22: accurate to about 0.5".
export function nutationLon(T) {
  const om = 125.04452 - 1934.136261 * T;
  const Ls = 280.4665 + 36000.7698 * T;
  const Lm = 218.3165 + 481267.8813 * T;
  return -17.20 * sind(om) - 1.32 * sind(2 * Ls) - 0.23 * sind(2 * Lm) + 0.21 * sind(2 * om);
}

// Rigorous ecliptic precession from J2000 to the ecliptic and equinox of date (Meeus 21.5, 21.6).
export function precessEcliptic(lon, lat, T) {
  const eta = ((47.0029 - 0.03302 * T + 0.000060 * T * T) * T) / 3600;
  const Pi = 174.876384 + (3289.4789 * T + 0.60622 * T * T) / 3600;
  const p = (5029.0966 * T + 1.11113 * T * T - 0.000006 * T ** 3) / 3600;
  const A = cosd(eta) * cosd(lat) * sind(Pi - lon) - sind(eta) * sind(lat);
  const B = cosd(lat) * cosd(Pi - lon);
  const C = cosd(eta) * sind(lat) + sind(eta) * cosd(lat) * sind(Pi - lon);
  return { lon: norm360(p + Pi - Math.atan2(A, B) * R2D), lat: Math.asin(C) * R2D };
}

// General precession in longitude from J2000, arcsec (IAU 2006, P03).
export const precessionLon = (T) => 5028.796195 * T + 1.1054348 * T * T;

// Lahiri (Chitrapaksha) ayanamsha. The Calendar Reform Committee (1955) fixed the zero point as
// the point whose true tropical longitude was 23 deg 15' 00" on 1956 March 21, 0h UT (true value,
// nutation included). Here the mean value is carried with IAU 2006 precession; 'true' adds
// nutation. Software packages differ from each other by about a second of arc; this is an
// approximation and is labelled as one.
const LAHIRI_1956_TRUE = 23 + 15 / 60;
const T1956 = (2435553.5 - 2451545.0) / 36525;
const LAHIRI_1956_MEAN = LAHIRI_1956_TRUE - nutationLon(T1956) / 3600;
export function lahiri(jdTT, kind = 'mean') {
  const T = (jdTT - 2451545.0) / 36525;
  const mean = LAHIRI_1956_MEAN + (precessionLon(T) - precessionLon(T1956)) / 3600;
  return kind === 'true' ? mean + nutationLon(T) / 3600 : mean;
}

// ---------------------------------------------------------------- planets (JPL approximate elements)

// JPL SSD "Approximate Positions of the Planets", Table 2a (3000 BC - 3000 AD) and Table 2b.
// [a, e, I, L, varpi, Omega] and rates per Julian century; angles in degrees, J2000 ecliptic.
export const JPL_ELEMENTS = {
  mercury: { el: [0.38709843, 0.20563661, 7.00559432, 252.25166724, 77.45771895, 48.33961819], rate: [0.0, 0.00002123, -0.00590158, 149472.67486623, 0.15940013, -0.12214182] },
  venus: { el: [0.72332102, 0.00676399, 3.39777545, 181.97970850, 131.76755713, 76.67261496], rate: [-0.00000026, -0.00005107, 0.00043494, 58517.81560260, 0.05679648, -0.27274174] },
  emb: { el: [1.00000018, 0.01673163, -0.00054346, 100.46691572, 102.93005885, -5.11260389], rate: [-0.00000003, -0.00003661, -0.01337178, 35999.37306329, 0.31795260, -0.24123856] },
  mars: { el: [1.52371243, 0.09336511, 1.85181869, -4.56813164, -23.91744784, 49.71320984], rate: [0.00000097, 0.00009149, -0.00724757, 19140.29934243, 0.45223625, -0.26852431] },
  jupiter: { el: [5.20248019, 0.04853590, 1.29861416, 34.33479152, 14.27495244, 100.29282654], rate: [-0.00002864, 0.00018026, -0.00322699, 3034.90371757, 0.18199196, 0.13024619], bcsf: [-0.00012452, 0.06064060, -0.35635438, 38.35125] },
  saturn: { el: [9.54149883, 0.05550825, 2.49424102, 50.07571329, 92.86136063, 113.63998702], rate: [-0.00003065, -0.00032044, 0.00451969, 1222.11494724, 0.54179478, -0.25015002], bcsf: [0.00025899, -0.13434469, 0.87320147, 38.35125] },
};
// JPL's stated nominal heliocentric-longitude errors for 3000 BC - 3000 AD, arcsec.
export const JPL_ERROR_ARCSEC = { mercury: 20, venus: 40, emb: 40, mars: 100, jupiter: 600, saturn: 1000 };

export function solveKepler(M, e) {
  // M, E in degrees
  let E = M + R2D * e * sind(M);
  for (let i = 0; i < 30; i++) {
    const dM = M - (E - R2D * e * sind(E));
    const dE = dM / (1 - e * cosd(E));
    E += dE;
    if (Math.abs(dE) < 1e-12) break;
  }
  return E;
}

// Heliocentric ecliptic J2000 rectangular coordinates (AU) at TT Julian centuries T.
export function heliocentric(body, T) {
  const { el, rate, bcsf } = JPL_ELEMENTS[body];
  const [a, e, I, L, vp, Om] = el.map((v, i) => v + rate[i] * T);
  let M = L - vp;
  if (bcsf) { const [b, c, s, f] = bcsf; M += b * T * T + c * cosd(f * T) + s * sind(f * T); }
  M = ((M + 180) % 360 + 360) % 360 - 180;
  const w = vp - Om;
  const E = solveKepler(M, e);
  const xp = a * (cosd(E) - e);
  const yp = a * Math.sqrt(1 - e * e) * sind(E);
  const cw = cosd(w), sw = sind(w), cO = cosd(Om), sO = sind(Om), cI = cosd(I), sI = sind(I);
  return [
    (cw * cO - sw * sO * cI) * xp + (-sw * cO - cw * sO * cI) * yp,
    (cw * sO + sw * cO * cI) * xp + (-sw * sO + cw * cO * cI) * yp,
    sw * sI * xp + cw * sI * yp,
  ];
}

const LIGHT_DAYS_PER_AU = 0.0057755183;
const KAPPA = 20.49552; // constant of aberration, arcsec

// Apparent geocentric ecliptic longitude/latitude of date (degrees) for sun|mercury|venus|mars|jupiter|saturn.
// Includes light time, annual aberration, precession and nutation. Earth = Earth-Moon barycenter.
export function geocentric(body, jdTT) {
  const T = (jdTT - 2451545.0) / 36525;
  const earth = heliocentric('emb', T);
  let x, y, z, dist;
  if (body === 'sun') {
    [x, y, z] = earth.map((v) => -v);
    dist = Math.hypot(x, y, z);
  } else {
    let tau = 0;
    for (let i = 0; i < 3; i++) {
      const p = heliocentric(body, T - tau / 36525);
      [x, y, z] = [p[0] - earth[0], p[1] - earth[1], p[2] - earth[2]];
      dist = Math.hypot(x, y, z);
      tau = dist * LIGHT_DAYS_PER_AU;
    }
  }
  let lon = norm360(Math.atan2(y, x) * R2D);
  let lat = Math.atan2(z, Math.hypot(x, y)) * R2D;
  // annual aberration (Meeus 23.2), Sun's true longitude from the same theory
  const sunLon = norm360(Math.atan2(-earth[1], -earth[0]) * R2D);
  if (body === 'sun') lon -= KAPPA / 3600 / dist;
  else {
    lon += (-KAPPA * cosd(sunLon - lon) / cosd(lat)) / 3600;
    lat += (-KAPPA * sind(sunLon - lon) * sind(lat)) / 3600;
  }
  const pr = precessEcliptic(lon, lat, T);
  return { lon: norm360(pr.lon + nutationLon(T) / 3600), lat: pr.lat, dist };
}

// ---------------------------------------------------------------- Moon (Meeus ch. 47, main terms)

// [D, M, M', F, coefficient in 1e-6 degree]
const MOON_LON = [
  [0, 0, 1, 0, 6288774], [2, 0, -1, 0, 1274027], [2, 0, 0, 0, 658314], [0, 0, 2, 0, 213618],
  [0, 1, 0, 0, -185116], [0, 0, 0, 2, -114332], [2, 0, -2, 0, 58793], [2, -1, -1, 0, 57066],
  [2, 0, 1, 0, 53322], [2, -1, 0, 0, 45758], [0, 1, -1, 0, -40923], [1, 0, 0, 0, -34720],
  [0, 1, 1, 0, -30383], [2, 0, 0, -2, 15327], [0, 0, 1, 2, -12528], [0, 0, 1, -2, 10980],
  [4, 0, -1, 0, 10675], [0, 0, 3, 0, 10034], [4, 0, -2, 0, 8548], [2, 1, -1, 0, -7888],
  [2, 1, 0, 0, -6766], [1, 0, -1, 0, -5163], [1, 1, 0, 0, 4987], [2, -1, 1, 0, 4036],
  [2, 0, 2, 0, 3994], [4, 0, 0, 0, 3861], [2, 0, -3, 0, 3665], [0, 1, -2, 0, -2689],
  [2, 0, -1, 2, -2602], [2, -1, -2, 0, 2390], [1, 0, 1, 0, -2348], [2, -2, 0, 0, 2236],
  [0, 1, 2, 0, -2120], [0, 2, 0, 0, -2069], [2, -2, -1, 0, 2048], [2, 0, 1, -2, -1773],
  [2, 0, 0, 2, -1595], [4, -1, -1, 0, 1215], [0, 0, 2, 2, -1110], [3, 0, -1, 0, -892],
  [2, 1, 1, 0, -810], [4, -1, -2, 0, 759], [0, 2, -1, 0, -713], [2, 2, -1, 0, -700],
  [2, 1, -2, 0, 691], [2, -1, 0, -2, 596], [4, 0, 1, 0, 549], [0, 0, 4, 0, 537],
  [4, -1, 0, 0, 520], [1, 0, -2, 0, -487], [2, 1, 0, -2, -399], [0, 0, 2, -2, -381],
  [1, 1, 1, 0, 351], [3, 0, -2, 0, -340], [4, 0, -3, 0, 330], [2, -1, 2, 0, 327],
  [0, 2, 1, 0, -323], [1, 1, -1, 0, 299], [2, 0, 3, 0, 294],
];
const MOON_LAT = [
  [0, 0, 0, 1, 5128122], [0, 0, 1, 1, 280602], [0, 0, 1, -1, 277693], [2, 0, 0, -1, 173237],
  [2, 0, -1, 1, 55413], [2, 0, -1, -1, 46271], [2, 0, 0, 1, 32573], [0, 0, 2, 1, 17198],
  [2, 0, 1, -1, 9266], [0, 0, 2, -1, 8822], [2, -1, 0, -1, 8216], [2, 0, -2, -1, 4324],
  [2, 0, 1, 1, 4200], [2, 1, 0, -1, -3359], [2, -1, -1, 1, 2463], [2, -1, 0, 1, 2211],
  [2, -1, -1, -1, 2065], [0, 1, -1, -1, -1870], [4, 0, -1, -1, 1828], [0, 1, 0, 1, -1794],
];

export function moonArguments(T) {
  return {
    Lp: 218.3164477 + 481267.88123421 * T - 0.0015786 * T * T + T ** 3 / 538841 - T ** 4 / 65194000,
    D: 297.8501921 + 445267.1114034 * T - 0.0018819 * T * T + T ** 3 / 545868 - T ** 4 / 113065000,
    M: 357.5291092 + 35999.0502909 * T - 0.0001536 * T * T + T ** 3 / 24490000,
    Mp: 134.9633964 + 477198.8675055 * T + 0.0087414 * T * T + T ** 3 / 69699 - T ** 4 / 14712000,
    F: 93.2720950 + 483202.0175233 * T - 0.0036539 * T * T - T ** 3 / 3526000 + T ** 4 / 863310000,
  };
}

// Apparent geocentric ecliptic longitude/latitude of date of the Moon (degrees), TT.
export function moon(jdTT) {
  const T = (jdTT - 2451545.0) / 36525;
  const { Lp, D, M, Mp, F } = moonArguments(T);
  const E = 1 - 0.002516 * T - 0.0000074 * T * T;
  const term = ([d, m, mp, f, c], fn) => c * Math.abs(E) ** Math.abs(m) * fn(d * D + m * M + mp * Mp + f * F);
  let sl = 0; for (const t of MOON_LON) sl += term(t, sind);
  let sb = 0; for (const t of MOON_LAT) sb += term(t, sind);
  const A1 = 119.75 + 131.849 * T, A2 = 53.09 + 479264.290 * T, A3 = 313.45 + 481266.484 * T;
  sl += 3958 * sind(A1) + 1962 * sind(Lp - F) + 318 * sind(A2);
  sb += -2235 * sind(Lp) + 382 * sind(A3) + 175 * sind(A1 - F) + 175 * sind(A1 + F) + 127 * sind(Lp - Mp) - 115 * sind(Lp + Mp);
  return { lon: norm360(Lp + sl / 1e6 + nutationLon(T) / 3600), lat: sb / 1e6 };
}

// ---------------------------------------------------------------- one call for a whole sky

export const MODERN_BODIES = ['sun', 'moon', 'mercury', 'venus', 'mars', 'jupiter', 'saturn'];

// Tropical apparent longitudes of date for all bodies at jdTT; sidereal = tropical - ayanamsha.
export function modernSky(jdTT, { frame = 'tropical' } = {}) {
  const ay = frame === 'sidereal' ? lahiri(jdTT, 'true') : 0;
  const out = {};
  for (const b of MODERN_BODIES) {
    const p = b === 'moon' ? moon(jdTT) : geocentric(b, jdTT);
    out[b] = { lon: norm360(p.lon - ay), lat: p.lat };
  }
  return out;
}

// Smallest arc (degrees) containing all the given longitudes.
export function spread(lons) {
  const s = [...lons].map(norm360).sort((a, b) => a - b);
  let maxGap = 360 - s[s.length - 1] + s[0];
  for (let i = 1; i < s.length; i++) maxGap = Math.max(maxGap, s[i] - s[i - 1]);
  return 360 - maxGap;
}

export const angDiff = (a, b) => { const d = norm360(a - b); return d > 180 ? d - 360 : d; };

// ---------------------------------------------------------------- Surya Siddhanta true positions (module 8)

// SS 1.41-44: revolutions in a kalpa (1000 Mahayugas) of the apsides (eastward) and nodes (westward).
export const SS_APSIS_KALPA = { sun: 387, mars: 204, mercury: 368, jupiter: 900, venus: 535, saturn: 39 };
export const SS_NODE_KALPA = { mars: 214, mercury: 488, jupiter: 174, venus: 903, saturn: 662 };

// Longitude of a slow apsis or node, counted (like the planets) from the end of creation.
export function ssSlowLongitude(revPerKalpa, A) {
  // epoch: rev * 452.75 / 1000 = rev * 1811 / 4000 revolutions
  const num = BigInt(revPerKalpa) * 1811n;
  const epochFrac = Number(((num % 4000n) + 4000n) % 4000n) / 4000;
  const perDay = revPerKalpa / (1000 * SS_CIVIL_DAYS);
  return norm360(360 * epochFrac + 360 * ((perDay * A) % 1));
}
export const ssApsis = (body, A) => (body === 'moon' ? ssMeanLongitude('moonApogee', A) : ssSlowLongitude(SS_APSIS_KALPA[body], A));
export const ssNode = (body, A) => (body === 'moon' ? ssMeanLongitude('moonNode', A) : norm360(-ssSlowLongitude(SS_NODE_KALPA[body], A)));

// SS 2.34-37: epicycle circumferences in degrees, [at the end of even quadrants, at the end of odd quadrants].
export const SS_MANDA = { sun: [14, 14 - 20 / 60], moon: [32, 32 - 20 / 60], mars: [75, 72], mercury: [30, 28], jupiter: [33, 32], venus: [12, 11], saturn: [49, 48] };
export const SS_SIGHRA = { mars: [235, 232], mercury: [133, 132], jupiter: [70, 72], venus: [262, 260], saturn: [39, 40] };

// The SS sine table (2.17-22, as tabulated by Burgess; print check of the verses pending): Rsines at every 3 deg 45', radius 3438'.
export const SS_RADIUS = 3438;
export const SS_SINES = [0, 225, 449, 671, 890, 1105, 1315, 1520, 1719, 1910, 2093, 2267, 2431, 2585, 2728, 2859, 2978, 3084, 3177, 3256, 3321, 3372, 3409, 3431, 3438];

// Rsine of any angle (degrees) by linear interpolation in the table (SS 2.31-32), in minutes.
export function ssSin(deg) {
  let x = norm360(deg), sign = 1;
  if (x >= 180) { x -= 180; sign = -1; }
  if (x > 90) x = 180 - x;
  const k = x / 3.75, i = Math.min(23, Math.floor(k));
  return sign * (SS_SINES[i] + (k - i) * (SS_SINES[i + 1] - SS_SINES[i]));
}
export const ssCos = (deg) => ssSin(deg + 90);
// Arc (degrees, -90..90) whose Rsine is v minutes (SS 2.33).
export function ssArcsin(v) {
  const sign = v < 0 ? -1 : 1; const a = Math.min(Math.abs(v), SS_RADIUS);
  let i = 0; while (i < 23 && SS_SINES[i + 1] < a) i++;
  return sign * 3.75 * (i + (a - SS_SINES[i]) / (SS_SINES[i + 1] - SS_SINES[i]));
}

// Epicycle at anomaly k (2.38): even value moved towards the odd value in proportion to |Rsine k| / R.
const epicycle = ([even, odd], k) => even + (odd - even) * Math.abs(ssSin(k)) / SS_RADIUS;

// Equation of the centre (manda phala), degrees, to be added to the planet (2.39). k = planet - apsis.
export function mandaPhala(body, lon, A) {
  const k = lon - ssApsis(body, A);
  const p = epicycle(SS_MANDA[body], k);
  return -ssArcsin(ssSin(k) * p / 360);
}
// Equation of the conjunction (sighra phala), degrees, to be added (2.40-42). k = sighrocca - planet.
export function sighraPhala(body, lon, sighrocca) {
  const k = sighrocca - lon;
  const p = epicycle(SS_SIGHRA[body], k);
  const bhuja = ssSin(k) * p / 360, koti = ssCos(k) * p / 360;
  const karna = Math.hypot(SS_RADIUS + koti, bhuja);
  return ssArcsin(SS_RADIUS * bhuja / karna);
}

// True (sidereal) longitude by the SS at A civil days from the Kali epoch. Returns the steps too.
// Sun and Moon: one manda correction (2.43). Mars to Saturn, and Mercury and Venus (whose 'mean planet'
// is the mean Sun and whose sighrocca is their own revolution): four steps (2.43-44):
// half sighra, half manda, then the full manda (found from the second result) applied to the mean planet,
// then the full sighra.
export function ssTrue(body, A) {
  if (body === 'sun' || body === 'moon') {
    const M = ssMeanLongitude(body, A);
    const m = mandaPhala(body, M, A);
    return { mean: M, lon: norm360(M + m), manda: m };
  }
  const inner = body === 'mercury' || body === 'venus';
  const M = inner ? ssMeanLongitude('sun', A) : ssMeanLongitude(body, A);
  const S = inner ? ssMeanLongitude(body + 'Sighra', A) : ssMeanLongitude('sun', A);
  const s1 = sighraPhala(body, M, S);
  const P1 = M + s1 / 2;
  const m2 = mandaPhala(body, P1, A);
  const P2 = P1 + m2 / 2;
  const m3 = mandaPhala(body, P2, A);
  const P3 = M + m3;
  const s4 = sighraPhala(body, P3, S);
  return { mean: M, sighrocca: S, steps: [s1 / 2, m2 / 2, m3, s4], lon: norm360(P3 + s4), manda: m3, sighra: s4 };
}

// ---------------------------------------------------------------- Indian eras (Vikram Samvat, Shaka)

// Instant (jdTT) near jdGuess where f(jd) crosses target (degrees), f increasing ~ linearly. Bisection.
function crossing(f, target, lo, hi) {
  const g = (jd) => angDiff(f(jd), target);
  for (let i = 0; i < 60; i++) { const mid = (lo + hi) / 2; if (g(mid) < 0) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}
const siderealSun = (tt) => norm360(geocentric('sun', tt).lon - lahiri(tt, 'true'));
const elongation = (tt) => norm360(moon(tt).lon - geocentric('sun', tt).lon);

// Sun's entry into a sidereal sign (Lahiri, modern positions), searched within +-20 days of jdGuess (TT).
export const sankranti = (signDeg, jdGuess) => crossing(siderealSun, signDeg, jdGuess - 20, jdGuess + 20);
// Last new moon (TT) before jd.
export function newMoonBefore(jd) {
  const back = elongation(jd) / 12.19; // days since new moon, roughly
  const guess = jd - back;
  return crossing(elongation, 0, guess - 3, guess + 3);
}
// Lunar new year: the new moon just before the Sun enters Mesha (Chaitradi) or Vrishchika (Kartikadi).
// (Years with an intercalary month are not treated specially here.)
export function lunarNewYear(gYear, kind = 'chaitra') {
  const guess = kind === 'chaitra' ? jdFromCalendar(gYear, 4, 14) : jdFromCalendar(gYear, 11, 16);
  return newMoonBefore(sankranti(kind === 'chaitra' ? 0 : 210, guess));
}

// Era years current at jdUT. Vikram Samvat and Shaka (Shalivahana) as used in panchangas start at
// Chaitra Shukla Pratipada; the Gujarati Vikram year starts at Kartika Shukla Pratipada; the Indian
// national calendar (Saka, official since 1957) starts on 22 March (21 March in Gregorian leap years).
export function eras(jdUT) {
  const tt = jdTTfromUT(jdUT);
  const { y } = calendarFromJD(jdUT);
  const afterC = tt >= lunarNewYear(y, 'chaitra');
  const afterK = tt >= lunarNewYear(y, 'kartika');
  const leap = (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
  const natStart = jdFromCalendar(y, 3, leap ? 21 : 22);
  return {
    vikramChaitradi: afterC ? y + 57 : y + 56,
    shaka: afterC ? y - 78 : y - 79,
    vikramKartikadi: afterK ? y + 57 : y + 56,
    nationalSaka: jdUT >= natStart ? y - 78 : y - 79,
    kaliCurrent: afterC ? y + 3101 + 1 : y + 3101, // current (not elapsed) Kali year, Chaitradi
  };
}

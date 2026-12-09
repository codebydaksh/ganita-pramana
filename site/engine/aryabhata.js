// Module 9: lunar eclipses by the Aryabhatiya (499 CE), compared with NASA's catalogue.
// Numbers from K. S. Shukla and K. V. Sarma, Aryabhatiya of Aryabhata, INSA, New Delhi, 1976:
// Gitika 3-4 (revolutions), 5 (Kali epoch), 7 (diameters), 8 (Moon's latitude), 9 (apogees), 10-12
// (epicycles, sines); introduction Table 1 (distances, after Bhaskara I); Gola 37-47 (eclipses).
import { KALI_JD, UJJAIN_LON, norm360, angDiff, ssSin, ssArcsin, SS_RADIUS } from './astronomy.js';

export const AR_REVOLUTIONS = { sun: 4320000, moon: 57753336, moonApogee: 488219, moonNode: -232226 };
export const AR_CIVIL_DAYS = 1577917500; // 1,58,22,37,500 rotations - 43,20,000 solar revolutions
export const AR_EARTH_ROTATIONS = 1582237500;
// The yuga began 3 quarter-yugas (3,240,000 years) before the Kali Yuga, with everything at 0 (Gitika 4-5).
export const AR_QUARTERS_TO_KALI = 3;
// Kali epoch for the Aryabhatiya: sunrise at Lanka (on the Ujjain meridian), 18 Feb 3102 BCE.
export const AR_EPOCH_UT = KALI_JD + 0.25 - UJJAIN_LON / 360;
export const arAhargana = (jdUT) => jdUT - AR_EPOCH_UT;

export function arEpochLongitude(body) {
  const r = BigInt(AR_REVOLUTIONS[body]) * 3n; // revolutions in 3 quarter-yugas, times 4
  return norm360(Number(((r % 4n) + 4n) % 4n) * 90);
}
export function arMean(body, A) {
  const rev = AR_REVOLUTIONS[body], D = BigInt(AR_CIVIL_DAYS), whole = Math.floor(A), frac = A - whole;
  const rem = ((BigInt(rev) * BigInt(whole)) % D + D) % D;
  return norm360(arEpochLongitude(body) + (Number(rem) / AR_CIVIL_DAYS) * 360 + (rev * frac / AR_CIVIL_DAYS) * 360);
}

export const AR_APOGEE_SUN = 78; // Gitika 9
export const AR_MANDA = { sun: 13.5, moon: 31.5 }; // Gitika 10-11 (same for odd and even quadrants)
export const AR_DIAMETER = { earth: 1050, sun: 4410, moon: 315 }; // yojanas, Gitika 7
export const AR_DISTANCE = { sun: 459585, moon: 34377 }; // mean distances in yojanas (Shukla, intro Table 1)
export const AR_MOON_INCLINATION = 4.5; // degrees, Gitika 8

// True longitude (manda only) and the distance factor karna/R.
export function arTrue(body, A) {
  const M = arMean(body, A), apogee = body === 'sun' ? AR_APOGEE_SUN : arMean('moonApogee', A);
  const k = M - apogee, p = AR_MANDA[body];
  const bhuja = ssSin(k) * p / 360, koti = ssSin(k + 90) * p / 360;
  return { lon: norm360(M - ssArcsin(bhuja)), karna: Math.hypot(SS_RADIUS + koti, bhuja) / SS_RADIUS };
}

// Gola 39-40: length of the Earth's shadow and its diameter at the Moon's distance (yojanas).
export function shadow(sunDist, moonDist) {
  const L = sunDist * AR_DIAMETER.earth / (AR_DIAMETER.sun - AR_DIAMETER.earth);
  return { length: L, diameterAtMoon: (L - moonDist) * AR_DIAMETER.earth / L };
}

// Full moon nearest A (true elongation 180 deg), by bisection.
export function arFullMoon(A) {
  const el = (a) => angDiff(arTrue('moon', a).lon - arTrue('sun', a).lon, 180);
  let lo = A - 16, hi = A + 16;
  // step to bracket a sign change from - to +
  let a = lo, prev = el(a);
  for (a = lo + 0.5; a <= hi; a += 0.5) { const cur = el(a); if (prev < 0 && cur >= 0 && cur - prev < 90) { lo = a - 0.5; hi = a; break; } prev = cur; }
  for (let i = 0; i < 50; i++) { const mid = (lo + hi) / 2; if (el(mid) < 0) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}

// Lunar eclipse at the full moon at A (Gola 38-44). Angles in minutes of arc.
export function arLunarEclipse(A) {
  const s = arTrue('sun', A), m = arTrue('moon', A);
  const node = arMean('moonNode', A);
  const beta = ssSin(m.lon - node) * (AR_MOON_INCLINATION * 60) / SS_RADIUS; // Rsine(moon - node) x 270' / R
  const moonDist = AR_DISTANCE.moon * m.karna, sunDist = AR_DISTANCE.sun * s.karna;
  const sh = shadow(sunDist, moonDist);
  const toArc = (lin) => lin / moonDist * SS_RADIUS; // linear size at the Moon's distance -> minutes
  const shadowSemi = toArc(sh.diameterAtMoon) / 2, moonSemi = toArc(AR_DIAMETER.moon) / 2;
  const eclipsed = Math.abs(beta) < shadowSemi + moonSemi;
  // daily motions (minutes/day), by differencing
  const rel = (angDiff(arTrue('moon', A + 0.5).lon, arTrue('moon', A - 0.5).lon) - angDiff(arTrue('sun', A + 0.5).lon, arTrue('sun', A - 0.5).lon)) * 60;
  const half = eclipsed ? Math.sqrt((shadowSemi + moonSemi) ** 2 - beta ** 2) / rel : 0; // days, Gola 41
  const totalHalf = Math.abs(beta) < shadowSemi - moonSemi ? Math.sqrt((shadowSemi - moonSemi) ** 2 - beta ** 2) / rel : 0; // Gola 42
  return {
    A, jdUT: A + AR_EPOCH_UT, beta, shadowSemi, moonSemi, eclipsed,
    magnitude: (shadowSemi + moonSemi - Math.abs(beta)) / (2 * moonSemi),
    total: Math.abs(beta) < shadowSemi - moonSemi, halfDuration: half, halfTotality: totalHalf,
  };
}

// All lunar eclipses predicted between two Julian Days (UT).
export function arEclipsesBetween(jd1, jd2) {
  const out = []; const syn = AR_CIVIL_DAYS / (AR_REVOLUTIONS.moon - AR_REVOLUTIONS.sun);
  let A = arFullMoon(arAhargana(jd1) + 15);
  while (A + AR_EPOCH_UT < jd2) { const e = arLunarEclipse(A); if (e.eclipsed) out.push(e); A = arFullMoon(A + syn); }
  return out;
}

// ---------------------------------------------------------------- solar eclipses (geocentric test)

// New moon nearest A (true elongation 0).
export function arNewMoon(A) {
  const el = (a) => angDiff(arTrue('moon', a).lon - arTrue('sun', a).lon, 0);
  let lo = A - 16, hi = A + 16, prev = el(lo);
  for (let a = lo + 0.5; a <= hi; a += 0.5) { const cur = el(a); if (prev < 0 && cur >= 0 && cur - prev < 90) { lo = a - 0.5; hi = a; break; } prev = cur; }
  for (let i = 0; i < 50; i++) { const mid = (lo + hi) / 2; if (el(mid) < 0) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}

// Solar eclipse somewhere on Earth at the new moon at A. The Moon can be shifted by up to its horizontal
// parallax (Earth's radius seen from the Moon), so an eclipse is visible somewhere if
// |latitude| < Sun's semi-diameter + Moon's semi-diameter + parallax; a central (total or annular) eclipse
// somewhere if |latitude| < parallax. Total if the Moon looks larger than the Sun, else annular.
// This is a modern-style global test built only from the Aryabhatiya's numbers; the text itself computes
// the eclipse for a given place (Gola 33-34, parallax in longitude and latitude).
export function arSolarEclipse(A) {
  const s = arTrue('sun', A), m = arTrue('moon', A), node = arMean('moonNode', A);
  const beta = ssSin(m.lon - node) * (AR_MOON_INCLINATION * 60) / SS_RADIUS;
  const moonDist = AR_DISTANCE.moon * m.karna, sunDist = AR_DISTANCE.sun * s.karna;
  const sunSemi = AR_DIAMETER.sun / sunDist * SS_RADIUS / 2, moonSemi = AR_DIAMETER.moon / moonDist * SS_RADIUS / 2;
  const parallax = (AR_DIAMETER.earth / 2) / moonDist * SS_RADIUS - (AR_DIAMETER.earth / 2) / sunDist * SS_RADIUS;
  const somewhere = Math.abs(beta) < sunSemi + moonSemi + parallax;
  const central = Math.abs(beta) < parallax;
  return { A, jdUT: A + AR_EPOCH_UT, beta, sunSemi, moonSemi, parallax, eclipsed: somewhere, central, kind: !somewhere ? 'none' : !central ? 'partial' : moonSemi > sunSemi ? 'total' : 'annular' };
}
export function arSolarEclipsesBetween(jd1, jd2) {
  const out = []; const syn = AR_CIVIL_DAYS / (AR_REVOLUTIONS.moon - AR_REVOLUTIONS.sun);
  let A = arNewMoon(arAhargana(jd1) + 15);
  while (A + AR_EPOCH_UT < jd2) { const e = arSolarEclipse(A); if (e.eclipsed) out.push(e); A = arNewMoon(A + syn); }
  return out;
}

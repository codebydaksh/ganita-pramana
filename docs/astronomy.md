# Module 7: astronomy core, open points

Built: site/engine/astronomy.js, tests/astronomy.test.mjs (13 tests), site/astronomy/.

## What is checked
- Modern positions vs JPL Horizons (DE441) at 5 instants, 3102 BCE to 2000 CE. Worst errors:
  Moon 573" (3102 BCE), Saturn 1254" (2000 CE; JPL's own stated element error is 1000" heliocentric).
- SS epoch longitudes derived from 452.75 Mahayugas: planets 0, apogee 90, node 180.
- SS internal consistency: civil days = asterism risings - solar revolutions; 30 x synodic months = lunar days.
- Aryabhata: 3600 SS years after the epoch = 21 March 499 CE (Julian).
- Lahiri reproduces 23d15'00" true on 1956-03-21; mean value at J2000 = 23d51'24.8", agreeing with the
  ~23d51'25" from the Indian Astronomical Ephemeris formula quoted in secondary discussion.

## Findings shown on the page
- No exact conjunction at the Kali epoch: Sun, Moon and five planets spread over ~41 deg (Horizons); Saturn outlier.
- SS mean Sun drifts ~0.00236 deg/yr against the modern sidereal Sun (SS year 365.258756 d).

## Open
- Ujjain longitude: 75d46' used. Check what the SS / commentators actually take as the prime meridian
  offset and whether Lanka-Ujjain is meant to be exactly on one meridian. Changes the epoch by ~0.2 d only in UT.
- Frame-free drift test (planet minus Sun, Moon minus Sun) for module 8.
- Precession polynomials (Meeus 21.5) are fitted for a few millennia; Sun error 218" at 3102 BCE is
  probably mostly precession. Vondrak et al. 2011 long-term precession would tighten it.
- Moon theory: 59 terms is enough for display; eclipses (module 9) need the full table and a better
  long-term secular acceleration.
- Aryabhatiya 3.10: source and numerical summary recorded; full quotation omitted from the release.

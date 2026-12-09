# Module 10: Nilakantha, open points
Built: site/engine/nilakantha.js, tests/nilakantha.test.mjs, site/nilakantha/.
- Checked: TS 1.15-19 revolution numbers decoded from the print (pp. 9-10). 1.19: an earlier transcription 'khakha-dvy-atyashti'
  (1,577,917,200) was WRONG; Ramasubramanian-Sriram 2011 (p. 26 transliteration 'khakhakshatyashti', p. 27 English)
  give 1,577,917,500 (aksha = 5). Corrected 2026-12-07 (to confirm on the R-S page image).
- Identified in a literature search (2026-12-07; primary-source verification pending): latitudes TS 7.4b-7.6 (R-S pp. 391-394, Table 7.1; Sarma pp. 321-322,
  PDF 406-407); Kali dhruvas TS 1.35a-1.38a (R-S p. 43, Table 1.7 p. 45; Sarma p. 73, PDF 158); 576-year epoch rule
  1.38b-1.40a; Aryabhatiya-bhashya critique, Appendix F pp. 512-515.
- Finding: with the same (correct) mean values, Nilakantha's longitudes for Mercury and Venus are no better than the
  traditional scheme's (RMS ~2-3 deg both); both ride on the mean Sun. His gain is in the geometry and latitudes.
- Open: latitude theory (TS 2.? vikshepa, and Aryabhatiya-bhashya on Gola 3) to test the claimed improvement;
  his own mean positions at an epoch (dhruvas) to run his full system, not just its geometry;
  outer planets (TS 2.60-68a) and the Aryabhatiya-bhashya/Golasara statements on a Tychonic system.

## 2026-12-07: full system
- Read from the print: dhruvas TS 1.35-38a (Sarma p. 73, PDF 158); apsides TS 1.40 (p. 77, PDF 162);
  latitude rule TS 7.4b-5 and nodes/greatest latitudes 7.5-6 (pp. 321-322, PDF 398-399). Nodes x10: Mars 40, Mercury 20, Jupiter 80, Venus 60, Saturn 100. Greatest latitudes x10 (minutes):
  Mars 90, Mercury 120, Jupiter 60, Venus 120, Saturn 120.
- Dhruva signs: Sarma's commentary is ambiguous; signs chosen by test against the 1500 sky (all added, Mercury's
  36' subtracted). This is a fit of signs, not a reading: to confirm against R-S Table 1.7 (p. 45).
- Result (nilakanthaFull, tests): 1450-1550, Mercury lon RMS ~2.7 deg, lat ~0.7 deg; Venus lon 0.9-2.1, lat 0.2-0.6.
- Honest limit: using the unequated heliocentric mean as the latitude argument gives nearly identical errors.
- Open: outer planets; old SS latitude rule side by side; R-S Table 1.7 for the dhruva signs.

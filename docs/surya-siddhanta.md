# Module 8: Surya Siddhanta sky, open points

Built: ssTrue and helpers in site/engine/astronomy.js; site/engine/bhutasankhya.js; site/surya-siddhanta/;
tests in tests/astronomy.test.mjs and tests/bhutasankhya.test.mjs.

## Checked
- All revolution numbers, day counts, apsis/node revolutions and epicycles read from the 1859 print by
  decoding the word-numerals (40+ numbers); they agree with Burgess.
- Sine table within 1' of the true sine; Sun's greatest equation ~2 deg 10'; Venus's greatest sighra ~47 deg.
- At 21 March 499 CE every body is within 5 deg of the real sky (Lahiri frame).
- Frame-free (body minus Sun): Venus, Jupiter, Saturn agree best around 800-1100 CE.

## Open
- DONE: sine table 2.17-22 read from print pp. 68-69; one variant (18th sine 3178 printed vs 3177 Burgess).
- Desantara, bhujantara, latitudes not applied.
- Step order of 2.44 follows Burgess; note the commentators' alternatives.
- DONE: compared. Pingree dates the modern SS to c. 800 (consistent); Billard/Mercier's c. 500 is the older SS.

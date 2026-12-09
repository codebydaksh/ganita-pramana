# Module 1: Katapayadi

## What is implemented
- The Sadratnamala definition (standard Kerala system): table of digits, zero for na/ña/independent
  vowels, last consonant of a conjunct counts, vowelless consonants ignored, read right to left.
- The Aryabhata II variant (Mahasiddhanta 1.2) as an option: vowels have no value, every
  consonant counts, read left to right (Sarma 2012, pp. 49-50).
- Input in Devanagari or IAST. Anusvara, visarga, avagraha and punctuation carry no value.
- Encoder: every number, every choice of consonant per digit, with the count of encodings.
- Melakarta raga numbers from the first two syllables, with the documented exception
  Simhendramadhyamam (strict rule gives 87; the tradition uses 57).

## Verified
- Tests (`tests/katapayadi.test.mjs`): pi verse (both scripts), Narayaniyam Kali day, naṭanara,
  rāghavāya, Aryabhata II Mars revolutions, Melakarta examples, round trip for 0..3000 with all picks.
- Lean (`lean/GanitaPramana/Katapayadi.lean`): pi verse, Narayaniyam, examples, Melakarta,
  many-to-one, and `decode_encode` (every natural number has an encoding; decoding inverts encoding).
- `tests/lean-bridge.test.mjs`: the syllable lists in the Lean file equal the parser's output.

## Open points before release
1. Confirm the value of ḷa in Malayalam usage from Sarma 2012 p. 43 / Sarma 1972. Until then it is unassigned.
2. kṣa is read as k+ṣ (= 6) by the conjunct rule; find a source that discusses it explicitly.
3. Replace the Melakarta secondary source with a primary Carnatic text (for example the
   Sangraha Chudamani tradition) and record the edition.
4. Get the Devanagari of the rule verse and pi verse checked against K. V. Sarma's 2001 edition.
5. Optional (needs Mathlib): prove that 314159265358979324 is pi * 10^17 rounded to the nearest
   integer, using Mathlib's 20-digit bounds on pi.
6. Sanskrit review of all readings (see docs/METHOD.md).

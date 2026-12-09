# Module 2: Brahmagupta's rules for zero and negatives (BSS 18.30-35)

## Implemented
- Case rules for +, -, x exactly as listed in 18.30-33 (engine `site/engine/brahmagupta.js`,
  Lean `lean/GanitaPramana/Brahmagupta.lean`).
- Division: sign rules and 0/0 = 0 (18.34); non-zero / 0 kept as a "taccheda" fraction (18.35);
  0 / non-zero kept as a fraction of value 0 (18.35).

## Verified
- Lean: `add_is_int_add`, `sub_is_int_sub`, `mul_is_int_mul` for all integers;
  `div_sign_eq_mul_sign`; `zero_div_zero`, `lean_zero_div_zero`, `nonzero_div_zero_differs`;
  `square_of_negative`, `square_of_zero`.
- Tests: every integer pair in [-40, 40] for +, -, x, ÷; the 0/0 and 5/0 cases;
  every theorem named on the page exists in the Lean file.

## Open points before release
1. The Devanagari readings are recorded from Dvivedi 1902, pp. 309-310. The GRETIL IAST transcription is not included; its source is cited for comparison. Independent language review remains pending.
2. Check our English summaries against Colebrooke 1817, ch. XVIII (public domain).
3. The sign given to "their difference" in 18.30 is an interpretation (stated on the page).
4. Sanskrit review (see docs/METHOD.md).
5. Lean compiled locally 2026-12-07 (Lean 4.35.0); CI not yet run.

# Module 5: Madhava's series for pi with end corrections

## Implemented
- Exact rational (BigInt) estimates S(n) + (-1)^n F(n) for F = none, F1, F2, F3; correct decimals judged by
  |estimate - pi| < 0.5e-d against 80 known digits.
- Interactive race (n = 1..60) and a chart of correct decimals.

## Verified
- Lean (Mathlib): M_step, step_F1 (+ F1_denominator), step_F2, step_F3, S_three.
- Tests: the same three step identities in BigInt for n = 1..300; S(3) = 13/15; F3 after 31 terms gives
  10 decimals; ordering of the four methods at n = 20; page/Lean theorem names.

## Open points before release
1. DONE 2026-12-06: Yuktidipika 2.271-274 checked against Sarma 1977 p. 101 (page image).
2. DONE 2026-12-06: 2.295-296 transcribed from Sarma p. 103.
3. DONE: the F3 identity is Krishnachandran 2024 eq. (35) (sthaulya). Credit it; do not call it ours.
3a. Read 2.298-299 (p. 103) properly: 104348/33215 and 355/113. Possibly relevant to Hayashi's conjecture.
4. Next Lean target: convergence of M_F(n) to pi/4 (Mathlib's Leibniz series) and the alternating error bounds.
5. Lean compiled 2026-12-07 (Lean 4.35.0, Mathlib v4.35.0).

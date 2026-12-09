# Module 4: Narayana Pandita's magic squares (Ganitakaumudi ch. 14)

## Implemented
- Turagagati (knight's move) rules R.1-R.8 for 4x4 pandiagonal squares on the torus, as described by
  Jawalgekar, Sooryanarayan and Ramasubramanian; interactive board.
- Folding method (samputa-vidhi) for orders 4k: chadya + chadaka, as reconstructed by Sridharan and Srinivas.

## Verified
- Tests: folding gives pandiagonal magic squares for n = 4..24; the 8x8 equals N1 of arXiv:2108.08915
  (whose Table 1 has a typo); the 384 knight-move choices give 384 distinct pandiagonal squares; an independent
  exhaustive search finds exactly 384 pandiagonal 4x4 squares, the same set. Narayana's count is right.
- Lean (core, kernel decide): folding_4, folding_8, folding_12, folding_8_eq_N1, turagagati_example.

## Recorded source checks, 2026-12-06
- 14.10-12 (turagagati): Dvivedi 1942, pp. 358-359, checked against the scan.
- 14.24-29 (samagarbha samputa): Dvivedi 1942, pp. 373-375, read from the scan.
- Cow problem: Dvivedi 1936, Part I, chapter 3, pp. 126–127; numbering 13.22 / example 16 follows the secondary article, not the printed location.
- Sridharan and Srinivas, IJHS 47.4 (2012) pp. 589-605, bibliographic reference; scan not distributed.

## Open points
1. Higher-resolution check of the verse numbers inside 14.24-29; locate 13.22 and example 16 in Dvivedi Part II.
   DONE: odd-order folding 14.41-42 (pp. 387-389) implemented and tested against all three printed examples.
   Open: visamagarbha (n = 4k+2) rules 14.32-36 and 14.37 (pp. 381-385) not implemented; Lean proof of the odd
   construction (distinct entries via (r+c, r-c) mod n; magic because the sequences are arithmetic).
2. Lean: general theorem for all n = 4k remains a separate target. The count of 384 is proved in Pandiagonal384.lean.
3. Visamagarbha (4k+2) remains open in this project. Odd-order folding has a formal line-sum theorem; the cow recurrence is proved for every n in CowsGeneral.lean.
4. Lean compiled 2026-12-07 (Lean 4.35.0, Mathlib v4.35.0).

## 2026-12-07: cow problem, general proof (compiled 2026-12-07)
lean/GanitaPramana/CowsGeneral.lean: S(m) = sum_k C(m-2k, k) satisfies S(m+3) = S(m+2) + S(m) (Pascal, with
truncated subtraction handled); Narayana's rule (13.22, his repeated sums) equals S(n+2) = cows(n+2) for every n;
the multiplicative binomial in Narayana.lean is proved equal to Nat.choose. Replaces 'checked for n < 40' with 'all n'.
The identity itself is classical (compositions into parts 1 and 3); the point is that Narayana's verbal rule is it.

## 2026-12-07: plan for the 384 count in Lean
Linear algebra (exact rationals): the 16 line equations of a 4x4 pandiagonal square (4 rows, 4 columns, 8 broken
diagonals, each = 34) have rank 12, so the square has 4 free entries; the first row determines it. They also force
a(i,j) + a(i+2,j+2) = 17 and every 2x2 block = 34. Plan: (1) prove in Lean every cell is a fixed linear expression
of the first row; (2) count first rows giving a permutation of 1..16 by kernel computation (at most 16*15*14*13
candidates); (3) a bijection gives card = 384.

## 2026-12-08: 384 count proved in Lean
Pandiagonal384.lean, `count_384`: a list of exactly 384 distinct squares, and a square is pandiagonal magic with
entries 1..16 iff it is in the list. Route: `determined` (4 entries fix the square), torus shifts preserve the
property, `exists_one`, kernel search with 1 in the corner finds 24 (`good1_eq`, decide +kernel), 16 x 24 = 384.
Version 1 (kernel search over all 44,000 candidates) was stopped after 2 hours; version 2 builds in about 7 minutes.
Axioms: propext, Classical.choice, Quot.sound.

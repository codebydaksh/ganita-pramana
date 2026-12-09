# Module 3: chakravala

## Current verified status (9 December 2026)

The implemented two-sided chakravala program halts for every non-square integer n > 1,
returns a nontrivial solution of Pell's equation, and returns Mathlib's fundamental solution.
The proof identifies its first positive Pell convergent and establishes stability under additional fuel.
The pinned local Lean 4.35.0 / Mathlib v4.35.0 build and the eight principal axiom audits passed.

The program does not use historical composition shortcuts. Colebrooke's 1817 translation,
Vīja-gaṇita §§83–87, pp. 175–178, records the cyclic rule and the historical example for 61.
The program has a fixed tie-breaking policy. The separately verified `ChakravalaRuns.run_fundamental`
and `runs_agree` establish termination and agreement of normalized fundamental answers for arbitrary
admissible raw best-choice runs. `ChakravalaSteps.run_count` gives I = T + S and T <= I <= 2T,
where T counts raw transitions, S counts two-stage skips and I is the first positive Pell stage.
Both extension modules compiled and all nine extension axiom audits passed locally. These bounds
concern transition counts, not runtime or bit complexity.

The following dated sections record the development history; interim open targets are not
statements about the present status. Some older Lean module headers also record interim
open targets at the time of their development (including the coprimality, halting and linking
modules). They are retained in the verified source snapshot and do not supersede the
current results above.

## 2026-12-07: coprimality closed (compiled 2026-12-07)
lean/GanitaPramana/ChakravalaCoprime.lean: after any step b'a - a'b = 1, so gcd(a', b') = 1; and gcd(a, b) = 1 with
a^2 - n b^2 = k gives gcd(b, k) = 1. Hence along every run that only checks k | a + bm (Bhaskara's test) the other
two divisions are exact and the equation holds (`run2_invariant`, `chakravala_correct`). This is textbook
(e.g. Selenius 1975), not new. Still open: termination (Bauval 2014 route), minimality (Track A).

## 2026-12-07: termination, part 1 (initial development)
Following Bauval, arXiv:1406.6809 (2014), which corrects Ayyangar (1930).
lean/GanitaPramana/ChakravalaHalting.lean: `best_iff` (Bauval Prop. 1: m best mod k iff 4k'^2 + k^2 <= 4n) and
`successor_reduced` (Bauval Thm 3: the successor of a step is reduced, so steps can be run backwards).
Both statements checked exhaustively for n <= 700 (finite computations, 57,901 and 11,731 cases).
Numerics for the algorithm itself (n <= 3000): |k| < sqrt(n) at every step; the |k|-orbit always returns to k = 1.
Part 2 (to do): finitely many steps (k, k' < sqrt n, m^2 < 2n) + predecessor = reverse of successor => halting;
ties (n = k'^2 + k^2/4) handled as in Bauval Prop. 3. Then the signed version: |k| = 1 reached once or twice.
Warning found while testing: the map (k, m) -> (k', m') is NOT injective on all states with |k| < sqrt n
(e.g. n = 29); injectivity holds only on reduced steps, which is exactly why Theorem 3 is needed.

## 2026-12-07: termination, part 1 compiled; part 2 initially written
Part 1 (ChakravalaHalting.lean) compiles under Lean 4.35.0; #print axioms on best_iff and successor_reduced:
propext, Classical.choice, Quot.sound only. The hypothesis hkn of successor_reduced is unused (theorem is stronger).
Part 2 (ChakravalaHalting2.lean): halting for every n that is NOT a sum of two squares (e.g. all n = 3 mod 4),
for any run that picks a best m at every step, within 2n^3 + 1 steps. Key facts: ties need 4k^2 + k'^2 = 4n,
which forces n = a^2 + b^2; away from ties a reduced step has one predecessor; pigeonhole on a finite box.
Numerics (n <= 20000): ties occur in 734 of 19,859 non-square n, exactly the orbits that are not palindromic;
no orbit repeats a step before reaching k = 1.
Still open: n = a^2 + b^2 (Bauval Prop. 3, which the paper itself only sketches); start step (1, a0, k1) reduced;
link to the signed (a, b, k) run in Chakravala.lean.

Part 2 compiled 2026-12-07 (first try; imports narrowed afterwards, rebuilt). #print axioms on halts_not_sum_two_squares and pred_unique: propext, Classical.choice, Quot.sound only.

## 2026-12-08: parts 3-5 compiled (Lean 4.35.0), audits clean
ChakravalaLink.halts_bhaskara, ChakravalaChoose.choose_best, ChakravalaProgram.chakravala_halts: propext,
Classical.choice, Quot.sound only. Fixes made at compile time by the build machine (statements unchanged):
IsCoprime 1 0 base case; explicit index in mem_ok_of. Simulation before compiling: 2,101 n <= 3000
(non-square, not a sum of two squares), no k = -1, all stop with a valid solution, at most 73 steps.

## 2026-12-08: part 6 compiled (ties included)
ChakravalaHalting3.lean, `halts_general`: any run of best choices from a reduced first step with first entry 1
reaches k = 1 within (box n).card + 1 steps, for every n; ties allowed. Built in 25 s; audit clean.
Remaining for the program itself when n is a sum of two squares: the run may pass k = -1 and must reach +1.

## 2026-12-08: part 7 compiled; halting closed for every non-square n
ChakravalaProgramAll.lean, `chakravala_halts_all` (183 s, first try, audit clean). Route: part 6 gives |k| = 1;
the integer nearest sqrt n is the unique best choice when |k| = 1; so the run repeats with every k multiplied by
k_L; if k_L = -1 then k = +1 at step 2L. Simulation before compiling: 2,946 non-square n <= 3000, 430 pass k = -1.

## 2026-12-08: minimality closed (Track A)
PellCF.lean (T1), ChakravalaCF.lean (T2), PellMin.lean (T3), compiled and audited: `chakravala_least`.
PellFundamental.lean: the answer is Mathlib's `Pell.IsFundamental` solution; more fuel gives the same answer.
Details and numerics: docs/track-a.md. Priority record: docs/priority/chakravala.md.

## v1.1.0 (9 December 2026)

The historical composition shortcut solver, tie-independent counts and universal output agreement are now verified. See [the complete specification, examples and reproducibility record](historical-chakravala.md). Earlier notes above record the chronological v1.0.0 development.

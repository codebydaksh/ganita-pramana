# Lean build notes: every error we hit, and the fix

Toolchain: Lean 4.35.0, Mathlib v4.35.0 (Windows, offline build). Kept for reference so the same mistakes are not
made twice. Newest first within each file. "Statements unchanged" holds for every fix below: only proofs,
imports or performance changed.

## General lessons

1. **Never `import Mathlib` in a project file.** It made Lean build about 7,700 Mathlib modules (3,660 s) and the
   axiom audit then hung loading them. Import only the modules used; the build drops to minutes.
2. **Lemma names drift between Mathlib versions.** `le_or_lt` is gone in 4.35 (use `le_or_gt`, or state the split
   and prove it with `omega`). `push_neg` is deprecated (use `push Not`). `if_pos`/`if_neg` are deprecated
   (`ite_eq_left`/`ite_eq_right`); they still work as warnings.
3. **Missing instances look like strange errors.** `IsRightCancelAdd (Fin 4)` failing, or `simp` unable to cancel
   `i + -p + p` in `Fin 4`, meant the group structure on `Fin n` was not imported. Fix: import
   `Mathlib.Data.ZMod.Basic`.
4. **`nlinarith` can time out on easy identities when the context is large.** If the identity is linear in known
   equations, give it exactly: `linear_combination 4 * hq1 - htie`. Instant.
5. **Kernel computation (`decide +kernel`) is slow per case.** 44,000 cases ran for over 2 hours and were stopped.
   Cut the search by mathematics first (here: torus shifts, so only squares with 1 in the corner, about 3,000
   cases, 24 found), and check plain lists of numbers rather than functions on `Fin`.
6. **Plain `decide` runs in the elaborator and hits `maxRecDepth`** on large lists; `decide +kernel` does not.
7. **Case splits with `fin_cases` multiply.** 16 x 16 = 256 goals timed out; splitting rows and columns
   separately (2 x 64 goals) plus `set_option maxHeartbeats 4000000 in` fixed it.
8. **Coercions can change the meaning of a definition silently.** `fun b => ((b : ℤ) + 1, ...)` over
   `List.range 16` made `b : ℤ` and lifted the whole list to `List ℤ` (a monadic `do` coercion). Always annotate:
   `fun (b : ℕ) => ...`.
9. **`rw` closes goals only up to reducible unfolding.** After rewriting, a goal like `sqOf t = param 1 ...`
   (with `t` a `set` variable) may need an explicit `rfl`.
10. **Structure-instance syntax `{ k := ..., ... }` failed to parse** in one place; the anonymous constructor
    `⟨..., ...⟩` in field order works.
11. **`simp` cannot prove membership in `List.product` for a variable pair.** Destructure the pair and use
    `List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩`.
12. Always finish with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound` are acceptable
    (no `sorryAx`, no `Lean.ofReduceBool` from `native_decide`).

## File by file

### ChakravalaNontrivial.lean (b <> 0), 2026-12-08
- Compiled first time (14 s); `chakravala_solves` audit clean.

### ChakravalaProgramAll.lean (halting for every non-square n), 2026-12-08
- Compiled first time (183 s). Warnings only (deprecated `if_neg`).
- Written with explicit indices in `rw [rawM_of_ne n (L + (t + 1)) (by omega)]`: a `by omega` inside `rw` with an
  underscore index fails, because the tactic runs before the index is known.

### ChakravalaHalting3.lean (termination with ties), 2026-12-08
- `pair_facts`, lines 187 and 190: `nlinarith` timeout proving `(2 m1)^2 = (2k - k')^2`.
  Fix: `linear_combination 4 * hq1 - htie` and `linear_combination 4 * hopp - 4 * hq1 - htie`.
- line 193: `unexpected identifier; expected '}'` in `{ k := ..., hk' := ..., ... }`.
  Fix: anonymous constructor, with the rewritten `IsStep` fact (`hX2eq ▸ hX2`) moved to its own `have`.
- line 283: `unknown constant pair_facts`: only a consequence of the two errors above.
- Result: builds in 25 s; `halts_general` audit clean.

### Pandiagonal384.lean (Narayana's 384), 2026-12-08
- Version 1: kernel search over all 44,000 candidate squares (`goodTuples_length`, `goodTuples_nodup` by
  `decide +kernel`) ran over 2 hours and was stopped. Replaced by version 2 (torus shifts, 24 corner squares).
- `mem_pairs`: `simp [pairs, List.mem_product, List.mem_finRange]` left `p ∈ (finRange 4).product (finRange 4)`.
  Fix: `obtain ⟨a, b⟩ := p; exact List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩`.
- `shift_shift`: `simp` left `s (i + -p.1 + p.1) ... = s i j`; `isPerm_shift`: no `IsRightCancelAdd (Fin 4)`.
  Fix: `import Mathlib.Data.ZMod.Basic`.
- `pan_shift`: heartbeat timeout (256 goals). Fix: `pan_shift_row`, `pan_shift_col` (4 cases each),
  `shift_split`, `set_option maxHeartbeats 4000000 in`.
- `squares_length`: `simp` could not compute the length; then `decide` hit maximum recursion depth.
  Fix: `decide +kernel`.
- `squares_complete`: `mem_flatMap` type mismatch (`↑kb ∈ do let a ← List.range 16; pure ↑a`) because the
  lambdas in `tuples1` had integer arguments. Fix: `fun (b : ℕ) => ...`.
- `squares_complete`, `hsq`: `rw [determined s' hP', h00]` left `sqOf t = param 1 ...`. Fix: add `rfl`.
- Result: builds in about 7 minutes; `count_384` audit clean.

### ChakravalaProgram.lean (the program halts), 2026-12-08
- Compiled first time. Warnings only (`haveI` style, deprecated `if_pos`/`if_neg`).

### ChakravalaChoose.lean (`choose` returns a best m), 2026-12-07
- `mem_ok_of`: the membership proof through `List.filter`/`List.map`/`List.range` did not go through.
  Fix (build machine): make the natural-number index explicit (`i := (m - (R - 2K - 2)).toNat`), prove it is in
  range, and that its value is the candidate.

### ChakravalaLink.lean (halting applies to the (a, b, k) run), 2026-12-07
- `run_inv` base case: `simp` left `IsCoprime (1 : ℤ) 0` open. Fix: `isCoprime_one_left`.
- Imports reduced to `GanitaPramana.ChakravalaCoprime` and `GanitaPramana.ChakravalaHalting2`.

### ChakravalaHalting2.lean (halting, n not a sum of two squares), 2026-12-07
- Compiled first time, but with `import Mathlib`: 3,660 s, and the audit hung. Fix: narrowed imports
  (`Mathlib.Algebra.Order.Ring.Abs`, `Mathlib.Algebra.Group.Int.Even`, `Mathlib.Data.Int.Interval`,
  `Mathlib.Data.Finset.Prod`, `Mathlib.Data.Finset.Card`, tactics); rebuild 757 s; audit seconds.

### ChakravalaHalting.lean (Bauval's two lemmas), 2026-12-07
- `Unknown identifier le_or_lt` (three places), then `rcases` failures as a consequence.
  Fix: explicit splits such as `(show 0 ≤ t ∨ t < 0 by omega)`.
- `push_neg` deprecated: replaced by `push Not`. Imports narrowed from `import Mathlib`.

### Earlier modules (moved from Lean 4.15 to 4.35), 2026-12-07
- Brahmagupta: addition and subtraction proofs fixed by applying `diff_toInt` before unfolding `Q.toInt`.
- Folding and CowsGeneral: proofs repaired for 4.35.
- Chakravala worked examples: `decide` changed to `decide +kernel`.
- Narayana `folding_12`: `set_option maxRecDepth 8192 in`.
- Toolchain: project moved from Lean 4.15.0 to 4.35.0, Mathlib v4.35.0.

## PellCF.lean (Track A, T1), 2026-12-08
- Round 1: `Int.ediv_add_emod` is unknown in Lean 4.35.0. Fix: use `Int.emod_add_ediv` (a % b + b * (a / b) = a)
  and turn it into the needed order with `linarith`. Fallback if that is also missing: `Int.emod_def`.
- Unused-variable warning on `hl` in `red_core`: renamed `_hl` (the bound r - P < Q is not needed for the step).
- Lesson: check core Int div/mod lemma names against the installed toolchain; they have been renamed between versions.
- Round 2: `Int.emod_add_ediv` is also unknown in 4.35.0. Fix: helper `divmod` that tries every known name
  (`ediv_add_emod`, `mul_ediv_add_emod`, `emod_add_ediv`, `emod_add_mul_ediv`, `emod_def`) inside `first | ...`,
  so the file survives renames.
- Audit file: `Set-Content -Encoding utf8` in Windows PowerShell 5 writes a byte-order mark, and Lean reports
  "expected token" at 1:0. Write audit files with `-Encoding ascii`.
- Round 3: built. `exact?` reports the 4.35.0 name: `Int.mul_ediv_add_emod A B : B * (A / B) + A % B = A`.
  `divmod` now uses it directly (removes the unused-tactic warnings).
- Lesson: when a core lemma name fails once, run `exact?` on the exact statement at once instead of guessing.

## ChakravalaCF.lean (Track A, T2), 2026-12-08
- Compiled first time (round 4 of Track A). Warnings only (deprecated `if_pos`/`if_neg`). Audit clean for `J_cf`,
  `best_cases`, `next_rep`, `raw_visit`, `chak_first`, `chakravala_first_cf`.
- Written without a local Lean. Precautions taken: `ChakravalaProgram.norm` written in full
  (Mathlib exports a root `norm`); equalities closed with `linear_combination`, not `linarith`; `nlinarith` given
  explicit product hints; `pow_add` instead of `pow_succ` on `i + 2`; all `linear_combination` coefficients checked
  numerically as polynomial identities.

## PellMin.lean (Track A, T3), 2026-12-08
- Compiled first time (round 5 of Track A). Audit clean for `norm_form`, `concave_gt`, `gamma_gt`, `gamma_eq`,
  `descent`, `chakravala_least`.
- Two linter warnings ("variable not explicitly referenced": `hn` in `r_ge_one`, `ha` in `concave_gt`) are false
  alarms: `nlinarith` uses those hypotheses from the context. Left as they are.

## Release cleanup, 2026-12-08 (compiled; consolidated verification passed 2026-12-09)
- `if_pos` / `if_neg` renamed to `ite_eq_left` / `ite_eq_right` (the replacement the 4.35.0 deprecation hint names)
  in Katapayadi, ChakravalaProgram, ChakravalaProgramAll, ChakravalaCF.
- Unused variables renamed with `_` (ChakravalaHalting, ChakravalaChoose, ChakravalaProgram, PellMin);
  `haveI` -> `have` (ChakravalaProgram); no-op `push_cast` removed (Madhava); `omit [NeZero n] in` (Folding).
- GanitaPramana.lean had `import GanitaPramana.PellMin` three times (Add-Content run more than once). Fixed.
- New: PellFundamental.lean (Mathlib's `Pell.IsFundamental`, fuel stability). Imports Mathlib.NumberTheory.Pell.

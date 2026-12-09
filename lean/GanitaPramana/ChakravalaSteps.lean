/-
Extension B: exact iteration count. Terminal stage = transitions + skips.
Author: codebydaksh

Imports ChakravalaRuns.

For an admissible run X (any tie-breaking, ChakravalaRuns.Admissible), count the skips up to time t:
  skipCount t = number of u < t such that X u represents some stage i and X (u+1) represents stage i + 2.
Indexing: raw stage 0 is the start (1, 0, 1) at time 0; T is the first time T >= 1 with k = +1; I is the stage
represented by X T, which is the first stage i >= 1 with (-1)^i Q_i = +1 (the same for every run).

Results:
* `stage_count`: if X t represents stage i then i = t + skipCount t.
* `skipCount_le`: skipCount t <= t.
* `run_count`: I = T + S with S = skipCount T; hence T <= I <= 2 T, i.e. ceil(I/2) <= T <= I, and T < I when S > 0.
This is a count of transitions of the raw run from (1, 0, 1). The program `chakravala`, which starts from the
normalised state after the first transition, performs T - 1 transitions. Nothing here is a claim about running
time or bit complexity.
Checked numerically before writing: all non-square n <= 1200, 8 random tie-breaking runs each; for n = 61:
T = 14, S = 8, I = 22.
Added 2026-12-09; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaRuns

namespace GanitaPramana.ChakravalaSteps
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaCF GanitaPramana.ChakravalaRuns

open Classical in
/-- Number of skips (transitions that jump two stages) among the first t transitions. -/
noncomputable def skipCount (n r : ℤ) (X : ℕ → State) : ℕ → ℕ
  | 0 => 0
  | t + 1 => skipCount n r X t +
      (if ∃ i, Rep n r (X t) i ∧ Rep n r (X (t + 1)) (i + 2) then 1 else 0)

theorem skipCount_le (n r : ℤ) (X : ℕ → State) : ∀ t, skipCount n r X t ≤ t
  | 0 => le_rfl
  | t + 1 => by
    have ih := skipCount_le n r X t
    rw [skipCount]
    split <;> omega

/-- The stage at time t is t plus the number of skips so far. -/
theorem stage_count (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∀ t i, Rep n r (X t) i → i = t + skipCount n r X t := by
  intro t
  induction t with
  | zero =>
    intro i hi
    obtain ⟨i0, hr0, -, hpos, -⟩ := run_visit n r hn hsq hr1 hr2 X M hX 0
    have hi0 : i0 = 0 := by
      rcases Nat.eq_zero_or_pos i0 with h | h
      · exact h
      · exact absurd (hpos h) (by omega)
    have := rep_unique n r hn hr1 hr2 hi hr0
    rw [skipCount]
    omega
  | succ t ih =>
    intro i hi
    obtain ⟨i0, hr, -, -, -⟩ := run_visit n r hn hsq hr1 hr2 X M hX t
    have hih := ih i0 hr
    obtain ⟨hX0, hbest, hstep⟩ := hX
    obtain ⟨hv, hab, -, -⟩ := run_inv n hn hsq X M hX0 hbest hstep t
    have hbk := coprime_b_k n _ hv hab
    rcases next_rep n r hr1 hr2 i0 (X t) (M t) hr hbk (hbest t) with h1 | ⟨h2, -⟩
    · rw [← hstep t] at h1
      have hii := rep_unique n r hn hr1 hr2 hi h1
      have hns : ¬ ∃ j, Rep n r (X t) j ∧ Rep n r (X (t + 1)) (j + 2) := by
        rintro ⟨j, hj1, hj2⟩
        have e1 := rep_unique n r hn hr1 hr2 hj1 hr
        have e2 := rep_unique n r hn hr1 hr2 hj2 h1
        omega
      rw [skipCount, ite_eq_right hns]
      omega
    · rw [← hstep t] at h2
      have hii := rep_unique n r hn hr1 hr2 hi h2
      have hs : ∃ j, Rep n r (X t) j ∧ Rep n r (X (t + 1)) (j + 2) := ⟨i0, hr, h2⟩
      rw [skipCount, ite_eq_left hs]
      omega

/-- Extension B, main theorem. For every admissible run (any tie-breaking), let T be the first time T >= 1 with
k = +1 and I the stage of X T (the first stage i >= 1 with (-1)^i Q_i = 1). Then I = T + S where S is the number
of skips before T; hence T <= I <= 2 T, and T < I whenever S > 0. -/
theorem run_count (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∃ T I : ℕ, 1 ≤ T ∧ (X T).k = 1 ∧ (∀ u, 1 ≤ u → u < T → (X u).k ≠ 1) ∧
      Rep n r (X T) I ∧ (-1) ^ I * (PellCF.cf n r I).Q = 1 ∧
      (∀ j, 1 ≤ j → j < I → (-1) ^ j * (PellCF.cf n r j).Q ≠ 1) ∧
      I = T + skipCount n r X T ∧ T ≤ I ∧ I ≤ 2 * T ∧ (0 < skipCount n r X T → T < I) := by
  obtain ⟨T, I, hT1, -, hTk, hmin, hrep, hnorm, hfirst⟩ := run_first_cf n r hn hsq hr1 hr2 X M hX
  have hc := stage_count n r hn hsq hr1 hr2 X M hX T I hrep
  have hle := skipCount_le n r X T
  exact ⟨T, I, hT1, hTk, hmin, hrep, hnorm, hfirst, hc, by omega, by omega, fun h => by omega⟩

end GanitaPramana.ChakravalaSteps

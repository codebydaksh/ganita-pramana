/-
Option 1B, residual lemma R2: which stages an admissible run can skip.
Author: codebydaksh

Candidate extension. Imports Extensions A and B and changes no existing module.

`skip_ineq`: if a best choice moves a run from stage i to stage i + 2, then 2 P_{i+1} + Q_i <= 2 Q_{i+1}
(the inequality of Proposition 6, case 2, now exported).
`run_visit2`: along any admissible run, every stage j + 1 below the current stage with
2 Q_{j+1} < 2 P_{j+1} + Q_j was visited at some time u >= 1. (Stages with Q = 1 are a special case.)
`q4_not_skippable`: if n > 25, every stage with Q = 4 satisfies that strict inequality.
`run_visit_q4`: hence, for n > 25, every stage with Q = 4 below the current stage was visited.
For n <= 25 the bound is sharp in principle; a Q = 4 stage is skippable only for n = 8, 13, 21 (checked up to
n = 20000). Not used here.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaSteps

namespace GanitaPramana.ChakravalaVisit
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaCF GanitaPramana.ChakravalaRuns

/-- A skip from stage i to stage i + 2 forces 2 P_{i+1} + Q_i <= 2 Q_{i+1}. -/
theorem skip_ineq (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) (s : State)
    (m : ℤ) (hrep : Rep n r s i) (hbk : IsCoprime s.b s.k) (hb : BestIn n s m)
    (h2 : Rep n r (step n m s) (i + 2)) :
    2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q ≤ 2 * (PellCF.cf n r (i + 1)).Q := by
  obtain ⟨e, he, hs⟩ := hrep
  subst hs
  have hc := sgn_cases i
  have hc2 := pm_sq hc
  have hQ := Q_pos n r hr1 hr2 i
  have hI := PellCF.inv_cf n r i
  have hJ := J_cf n r i
  have hP1 := PellCF.P_pos n r hr1 hr2 i
  have hred := PellCF.red_cf n r hr1 hr2 i
  unfold PellCF.Red at hred
  obtain ⟨-, hP2, -, -⟩ := hred
  have hP3 := P_next_lt r (PellCF.cf n r i).P (PellCF.cf n r i).Q hQ
  rcases best_cases n r ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q) e ((-1) ^ i) m
      (PellCF.cf n r i) hr1 hr2 hQ hc2 hI hJ hP1 hP2 hP3 hbk hb with hm | ⟨-, hineq⟩
  · exfalso
    have key := rep_step1 n ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q) e ((-1) ^ i)
      (PellCF.cf n r i) hQ hc2 hI hJ
    have hpow : (-1 : ℤ) ^ (i + 1) = -(-1) ^ i := by rw [pow_succ]; ring
    have h1 : Rep n r (step n m ⟨e * (PellCF.cf n r i).p1, e * (PellCF.cf n r i).q1,
        (-1) ^ i * (PellCF.cf n r i).Q⟩) (i + 1) := by
      refine ⟨e * (-1) ^ i, pm_mul he hc, ?_⟩
      rw [hm, hpow]
      exact key
    have := rep_unique n r hn hr1 hr2 h1 h2
    omega
  · exact hineq

/-- Every stage below the current one that cannot be skipped has been visited. -/
theorem run_visit2 (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∀ t : ℕ, ∃ i : ℕ, Rep n r (X t) i ∧ t ≤ i ∧ (1 ≤ i → 1 ≤ t) ∧
      ∀ j : ℕ, j + 1 < i →
        2 * (PellCF.cf n r (j + 1)).Q < 2 * (PellCF.cf n r (j + 1)).P + (PellCF.cf n r j).Q →
        ∃ u, 1 ≤ u ∧ u < t ∧ Rep n r (X u) (j + 1) := by
  obtain ⟨hX0, hbest, hstep⟩ := hX
  intro t
  induction t with
  | zero =>
    refine ⟨0, ⟨1, Or.inl rfl, ?_⟩, le_rfl, fun h => h, fun j hj _ => absurd hj (by omega)⟩
    rw [hX0]
    show (⟨1, 0, 1⟩ : State) = ⟨1 * 1, 1 * 0, (-1) ^ 0 * 1⟩
    norm_num
  | succ t ih =>
    obtain ⟨i, hrep, hti, hpos, hvis⟩ := ih
    obtain ⟨hv, hab, -, -⟩ := run_inv n hn hsq X M hX0 hbest hstep t
    have hbk := coprime_b_k n _ hv hab
    rcases next_rep n r hr1 hr2 i (X t) (M t) hrep hbk (hbest t) with h1 | ⟨h2, -⟩
    · refine ⟨i + 1, by rw [hstep t]; exact h1, by omega, fun _ => by omega, ?_⟩
      intro j hj hjQ
      rcases (show j + 1 < i ∨ j + 1 = i by omega) with hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · rw [hji]
        exact ⟨t, hpos (by omega), by omega, hrep⟩
    · have hsk := skip_ineq n r hn hr1 hr2 i (X t) (M t) hrep hbk (hbest t) h2
      refine ⟨i + 2, by rw [hstep t]; exact h2, by omega, fun _ => by omega, ?_⟩
      intro j hj hjQ
      rcases (show j + 1 < i ∨ j + 1 = i ∨ j + 1 = i + 1 by omega) with hji | hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · rw [hji]
        exact ⟨t, hpos (by omega), by omega, hrep⟩
      · have hj : j = i := by omega
        subst hj
        exfalso
        linarith

/-- For n > 25 a stage with Q = 4 can never be skipped. -/
theorem q4_not_skippable (n r : ℤ) (hn : 25 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (j : ℕ)
    (hQ4 : (PellCF.cf n r (j + 1)).Q = 4) :
    2 * (PellCF.cf n r (j + 1)).Q < 2 * (PellCF.cf n r (j + 1)).P + (PellCF.cf n r j).Q := by
  have hI := PellCF.inv_cf n r (j + 1)
  unfold PellCF.Inv at hI
  obtain ⟨hPQ, -, -, -, -⟩ := hI
  rw [PellCF.Q0_succ, hQ4] at hPQ
  have hP := PellCF.P_pos n r hr1 hr2 j
  have hQj := Q_pos n r hr1 hr2 j
  rw [hQ4]
  by_contra h
  have h' := not_lt.mp h
  have hP7 : 0 ≤ 7 - (PellCF.cf n r (j + 1)).P := by linarith
  have hP0 : 0 ≤ (PellCF.cf n r (j + 1)).P - 1 := by linarith
  nlinarith [mul_nonneg hP0 hP7]

/-- For n > 25, every stage with Q = 4 below the current stage of an admissible run was visited. -/
theorem run_visit_q4 (n r : ℤ) (hn : 1 < n) (hn25 : 25 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∀ t : ℕ, ∃ i : ℕ, Rep n r (X t) i ∧ t ≤ i ∧
      ∀ j : ℕ, j + 1 < i → (PellCF.cf n r (j + 1)).Q = 4 →
        ∃ u, 1 ≤ u ∧ u < t ∧ Rep n r (X u) (j + 1) := by
  intro t
  obtain ⟨i, hrep, hti, -, hvis⟩ := run_visit2 n r hn hsq hr1 hr2 X M hX t
  exact ⟨i, hrep, hti, fun j hj hQ4 => hvis j hj (q4_not_skippable n r hn25 hr1 hr2 j hQ4)⟩

end GanitaPramana.ChakravalaVisit

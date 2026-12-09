/-
Extension A: every run of Bhaskara's two-sided rule, however ties are broken, returns the fundamental solution.
Author: codebydaksh

Imports the preceding formalization modules.

`Admissible n X M` (an admissible run): raw signed states X t, multipliers M t, with
  X 0 = (1, 0, 1),  every M t a best choice at X t (`BestIn`, any tie-break),  X (t+1) = step n (M t) (X t).
This is the same notion of run as in ChakravalaLink (`run_inv`, `halts_bhaskara`). The deterministic program's
raw run is one admissible run (`rawRun_admissible`).

Results:
* `rep_unique`: a state represents at most one continued-fraction stage (p1 + q1 is strictly increasing).
* `run_visit`: along any admissible run the stage index rises by 1 or 2 per step and every stage j >= 1 with
  Q_j = 1 below the current stage has been visited at a time u >= 1.
* `run_first_cf`: any admissible run reaches k = +1 at some time T >= 1; at the first such T the state represents
  the first stage i >= 1 with (-1)^i Q_i = 1.
* `run_answer`: the normalised state (|a|, |b|, 1) at that first T equals the program's answer.
* `runs_agree`: two admissible runs give the same normalised answer.
* `run_fundamental`: that answer is Mathlib's `Pell.IsFundamental` solution (stated for n alone).
Halting for arbitrary runs comes from the stage argument, not from a new halting proof.
Checked numerically before writing: all non-square n <= 1200, 8 random tie-breaking runs each (832 ties met).
Added 2026-12-09; subsequently compiled successfully.
-/
import GanitaPramana.PellFundamental

namespace GanitaPramana.ChakravalaRuns
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaCF GanitaPramana.PellMin GanitaPramana.PellFundamental

/-- An admissible run of Bhaskara's rule: start (1, 0, 1), best choices with any tie-break, exact steps. -/
def Admissible (n : ℤ) (X : ℕ → State) (M : ℕ → ℤ) : Prop :=
  X 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (X t) (M t)) ∧ (∀ t, X (t + 1) = step n (M t) (X t))

/-- The deterministic program's raw run is admissible. -/
theorem rawRun_admissible (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    Admissible n (ChakravalaProgram.rawRun n) (ChakravalaProgram.rawM n) :=
  ⟨rfl, fun t => (ChakravalaProgram.raw_inv n hn hsq t).2, fun t => ChakravalaProgram.rawRun_succ n t⟩

/-! ### A state determines its stage -/

theorem sums_pos (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∀ i : ℕ, 1 ≤ (PellCF.cf n r i).p2 + (PellCF.cf n r i).q2 ∧
      1 ≤ (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1
  | 0 => by
    show (1 : ℤ) ≤ 0 + 1 ∧ (1 : ℤ) ≤ 1 + 0
    norm_num
  | i + 1 => by
    obtain ⟨h2, h1⟩ := sums_pos n r hn hr1 hr2 i
    have ha := a_ge_one n r hn hr1 hr2 i
    have hm := mul_le_mul_of_nonneg_right ha
      (show (0 : ℤ) ≤ (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 by linarith)
    refine ⟨h1, ?_⟩
    show (1 : ℤ) ≤ (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).p1 +
      (PellCF.cf n r i).p2 + ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).q1 +
      (PellCF.cf n r i).q2)
    linarith

theorem sum_lt (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) :
    (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 <
      (PellCF.cf n r (i + 1)).p1 + (PellCF.cf n r (i + 1)).q1 := by
  obtain ⟨h2, h1⟩ := sums_pos n r hn hr1 hr2 i
  have ha := a_ge_one n r hn hr1 hr2 i
  have hm := mul_le_mul_of_nonneg_right ha
    (show (0 : ℤ) ≤ (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 by linarith)
  show _ < (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).p1 +
    (PellCF.cf n r i).p2 + ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).q1 +
    (PellCF.cf n r i).q2)
  linarith

theorem stage_vec_inj (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) {i j : ℕ}
    (h : (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 = (PellCF.cf n r j).p1 + (PellCF.cf n r j).q1) :
    i = j :=
  (strictMono_nat_of_lt_succ (f := fun k => (PellCF.cf n r k).p1 + (PellCF.cf n r k).q1)
    (fun k => sum_lt n r hn hr1 hr2 k)).injective h

/-- A state represents at most one stage. -/
theorem rep_unique (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) {s : State}
    {i j : ℕ} (hi : Rep n r s i) (hj : Rep n r s j) : i = j := by
  obtain ⟨e, he, hs⟩ := hi
  obtain ⟨e', he', hs'⟩ := hj
  have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn hr1 hr2]
  obtain ⟨-, hp, hq, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 i
  obtain ⟨-, hp', hq', -, -⟩ := cf_nonneg n r hr1 hr2 hr0 j
  have heq := hs.symm.trans hs'
  simp only [State.mk.injEq] at heq
  obtain ⟨ha, hb, -⟩ := heq
  apply stage_vec_inj n r hn hr1 hr2
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> linarith

/-! ### Stages along an arbitrary admissible run -/

theorem run_visit (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∀ t : ℕ, ∃ i : ℕ, Rep n r (X t) i ∧ t ≤ i ∧ (1 ≤ i → 1 ≤ t) ∧
      ∀ j : ℕ, 1 ≤ j → j < i → (PellCF.cf n r j).Q = 1 →
        ∃ u, 1 ≤ u ∧ u < t ∧ Rep n r (X u) j := by
  obtain ⟨hX0, hbest, hstep⟩ := hX
  intro t
  induction t with
  | zero =>
    refine ⟨0, ⟨1, Or.inl rfl, ?_⟩, le_rfl, fun h => h, fun j hj1 hj2 _ => absurd hj2 (by omega)⟩
    rw [hX0]
    show (⟨1, 0, 1⟩ : State) = ⟨1 * 1, 1 * 0, (-1) ^ 0 * 1⟩
    norm_num
  | succ t ih =>
    obtain ⟨i, hrep, hti, hpos, hvis⟩ := ih
    obtain ⟨hv, hab, -, -⟩ := run_inv n hn hsq X M hX0 hbest hstep t
    have hbk := coprime_b_k n _ hv hab
    rcases next_rep n r hr1 hr2 i (X t) (M t) hrep hbk (hbest t) with h1 | ⟨h2, hQ2⟩
    · refine ⟨i + 1, by rw [hstep t]; exact h1, by omega, fun _ => by omega, ?_⟩
      intro j hj1 hj2 hjQ
      rcases (show j < i ∨ j = i by omega) with hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hj1 hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · subst hji
        exact ⟨t, hpos hj1, by omega, hrep⟩
    · refine ⟨i + 2, by rw [hstep t]; exact h2, by omega, fun _ => by omega, ?_⟩
      intro j hj1 hj2 hjQ
      rcases (show j < i ∨ j = i ∨ j = i + 1 by omega) with hji | hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hj1 hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · subst hji
        exact ⟨t, hpos hj1, by omega, hrep⟩
      · subst hji
        exact absurd hjQ (by omega)

/-- Q_i = 1 when (-1)^i Q_i = 1. -/
theorem Q_one_of_norm (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ)
    (h : (-1) ^ i * (PellCF.cf n r i).Q = 1) : (PellCF.cf n r i).Q = 1 := by
  have hQ := Q_pos n r hr1 hr2 i
  rcases sgn_cases i with hs | hs
  · rw [hs, one_mul] at h; exact h
  · rw [hs] at h; exfalso; linarith

/-- Any admissible run reaches k = +1; at the first time T >= 1 with k = 1 its state represents the first stage
i >= 1 with (-1)^i Q_i = 1. -/
theorem run_first_cf (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∃ T i : ℕ, 1 ≤ T ∧ 1 ≤ i ∧ (X T).k = 1 ∧ (∀ u, 1 ≤ u → u < T → (X u).k ≠ 1) ∧
      Rep n r (X T) i ∧ (-1) ^ i * (PellCF.cf n r i).Q = 1 ∧
      ∀ j, 1 ≤ j → j < i → (-1) ^ j * (PellCF.cf n r j).Q ≠ 1 := by
  classical
  obtain ⟨-, i0, hi01, -, hnorm0, hfirst0⟩ := chakravala_first_cf n r hn hsq hr1 hr2
  have hQi0 := Q_one_of_norm n r hr1 hr2 i0 hnorm0
  have hex : ∃ T, 1 ≤ T ∧ (X T).k = 1 := by
    obtain ⟨i, -, hti, -, hvis⟩ := run_visit n r hn hsq hr1 hr2 X M hX (i0 + 1)
    obtain ⟨u, hu1, -, hu3⟩ := hvis i0 hi01 (by omega) hQi0
    exact ⟨u, hu1, by rw [rep_k hu3]; exact hnorm0⟩
  obtain ⟨hT1, hTk⟩ := Nat.find_spec hex
  have hmin : ∀ u, 1 ≤ u → u < Nat.find hex → (X u).k ≠ 1 :=
    fun u hu1 hu hk => Nat.find_min hex hu ⟨hu1, hk⟩
  obtain ⟨I, hrepI, hTI, -, hvisI⟩ := run_visit n r hn hsq hr1 hr2 X M hX (Nat.find hex)
  have hkI := rep_k hrepI
  rw [hTk] at hkI
  have hIge : i0 ≤ I := by
    by_contra hc
    exact hfirst0 I (by omega) (by omega) hkI.symm
  have hIle : I ≤ i0 := by
    by_contra hc
    obtain ⟨u, hu1, hu2, hu3⟩ := hvisI i0 hi01 (by omega) hQi0
    exact hmin u hu1 hu2 (by rw [rep_k hu3]; exact hnorm0)
  have hIeq : I = i0 := le_antisymm hIle hIge
  exact ⟨Nat.find hex, i0, hT1, hi01, hTk, hmin, hIeq ▸ hrepI, hnorm0, hfirst0⟩

/-- The normalised answer of any admissible run, at its first k = +1 after the start, is the program's answer. -/
theorem run_answer (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible n X M) :
    ∃ T : ℕ, 1 ≤ T ∧ (X T).k = 1 ∧ (∀ u, 1 ≤ u → u < T → (X u).k ≠ 1) ∧
      ∃ fuel, chakravala n fuel (startState n) = ⟨((X T).a.natAbs : ℤ), ((X T).b.natAbs : ℤ), 1⟩ := by
  obtain ⟨fuel0, i0, hi01, hout0, hnorm0, hfirst0⟩ := chakravala_first_cf n r hn hsq hr1 hr2
  obtain ⟨T, I, hT1, hI1, hTk, hmin, hrep, hnormI, hfirstI⟩ := run_first_cf n r hn hsq hr1 hr2 X M hX
  have hIeq : I = i0 := by
    apply le_antisymm
    · by_contra hc
      exact hfirstI i0 hi01 (by omega) hnorm0
    · by_contra hc
      exact hfirst0 I hI1 (by omega) hnormI
  refine ⟨T, hT1, hTk, hmin, fuel0, ?_⟩
  rw [hout0]
  obtain ⟨e, he, hs⟩ := hrep
  have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn hr1 hr2]
  obtain ⟨-, hp, hq, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 I
  rw [hs]
  show (⟨(PellCF.cf n r i0).p1, (PellCF.cf n r i0).q1, 1⟩ : State) =
    ⟨((e * (PellCF.cf n r I).p1).natAbs : ℤ), ((e * (PellCF.cf n r I).q1).natAbs : ℤ), 1⟩
  rw [natAbs_pm e _ he hp, natAbs_pm e _ he hq, hIeq]

/-- Two admissible runs give the same normalised answer at their first k = +1. -/
theorem runs_agree (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) (X : ℕ → State) (M : ℕ → ℤ) (X' : ℕ → State) (M' : ℕ → ℤ)
    (hX : Admissible n X M) (hX' : Admissible n X' M') :
    ∃ T T' : ℕ, 1 ≤ T ∧ (X T).k = 1 ∧ (∀ u, 1 ≤ u → u < T → (X u).k ≠ 1) ∧
      1 ≤ T' ∧ (X' T').k = 1 ∧ (∀ u, 1 ≤ u → u < T' → (X' u).k ≠ 1) ∧
      (⟨((X T).a.natAbs : ℤ), ((X T).b.natAbs : ℤ), 1⟩ : State) =
        ⟨((X' T').a.natAbs : ℤ), ((X' T').b.natAbs : ℤ), 1⟩ := by
  obtain ⟨T, hT1, hTk, hmin, f1, hf1⟩ := run_answer n r hn hsq hr1 hr2 X M hX
  obtain ⟨T', hT1', hTk', hmin', f2, hf2⟩ := run_answer n r hn hsq hr1 hr2 X' M' hX'
  refine ⟨T, T', hT1, hTk, hmin, hT1', hTk', hmin', ?_⟩
  have hk1 : (chakravala n f1 (startState n)).k = 1 := by rw [hf1]
  have hk2 : (chakravala n f2 (startState n)).k = 1 := by rw [hf2]
  rw [← hf1, ← hf2, ← chak_more_fuel n f1 f2 _ hk1, ← chak_more_fuel n f2 f1 _ hk2, Nat.add_comm]

theorem isFund_congr {d x y x' y' : ℤ} (h : x ^ 2 - d * y ^ 2 = 1) (h' : x' ^ 2 - d * y' ^ 2 = 1)
    (hx : x = x') (hy : y = y') (hf : Pell.IsFundamental (Pell.Solution₁.mk x y h)) :
    Pell.IsFundamental (Pell.Solution₁.mk x' y' h') := by
  subst hx
  subst hy
  exact hf

/-- Extension A, main theorem. For every non-square n > 1 and every admissible run of Bhaskara's rule
(any tie-breaking), the run reaches k = +1, and at the first such time T >= 1 the normalised state (|a|, |b|) is
Mathlib's fundamental solution of x^2 - n y^2 = 1. -/
theorem run_fundamental (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) :
    ∃ T : ℕ, 1 ≤ T ∧ (X T).k = 1 ∧ (∀ u, 1 ≤ u → u < T → (X u).k ≠ 1) ∧
      ∃ h : ((X T).a.natAbs : ℤ) ^ 2 - n * ((X T).b.natAbs : ℤ) ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨hr1', hr2⟩ := ChakravalaProgram.isqrt_bounds n (by linarith)
  have hr1 : ((isqrt n.toNat : ℕ) : ℤ) ^ 2 < n := lt_of_le_of_ne hr1' (hsq _)
  obtain ⟨T, hT1, hTk, hmin, f1, hf1⟩ := run_answer n _ hn hsq hr1 hr2 X M hX
  obtain ⟨f2, hsol, hk2, hfund, -⟩ := chakravala_fundamental n hn hsq
  have hk1 : (chakravala n f1 (startState n)).k = 1 := by rw [hf1]
  have hsame : chakravala n f2 (startState n) =
      ⟨((X T).a.natAbs : ℤ), ((X T).b.natAbs : ℤ), 1⟩ := by
    rw [← hf1, ← chak_more_fuel n f2 f1 _ hk2, ← chak_more_fuel n f1 f2 _ hk1, Nat.add_comm]
  have hx : (chakravala n f2 (startState n)).a = ((X T).a.natAbs : ℤ) := by rw [hsame]
  have hy : (chakravala n f2 (startState n)).b = ((X T).b.natAbs : ℤ) := by rw [hsame]
  have h : ((X T).a.natAbs : ℤ) ^ 2 - n * ((X T).b.natAbs : ℤ) ^ 2 = 1 := by
    rw [← hx, ← hy]; exact hsol
  exact ⟨T, hT1, hTk, hmin, h, isFund_congr hsol h hx hy hfund⟩

end GanitaPramana.ChakravalaRuns

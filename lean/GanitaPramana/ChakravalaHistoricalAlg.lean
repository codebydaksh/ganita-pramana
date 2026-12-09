/-
The executable historical chakravala (cycle until an eligible additive, then the composition shortcut).
Author: codebydaksh

Candidate extension. Imports ChakravalaHistorical; changes no existing module.

`histLoop n s fuel`: from state s, if k is eligible return `shortcutValue n s`, otherwise take one step of the
  existing deterministic rule (`choose`, `step`) and continue. Returns `none` only when the fuel runs out.
`historical n fuel := histLoop n (rawRun n 1) fuel`: starts from the program's first state (the raw run after one
  step from the auxiliary (1, 0, 1), i.e. the start state (a0, 1, a0^2 - n) with signs kept).
`histScan` is the same scan indexed by raw time; `loop_eq` proves the two agree. All proofs go through `histScan`.
Results, for every non-square n > 1:
* `historical_correct`: any returned pair is Mathlib's fundamental solution.
* `historical_value`: with u the first raw time >= 1 with an eligible additive, `historical n fuel` is
  `some (shortcutValue n (rawRun n u))` exactly when fuel >= u, and `none` when fuel < u (exact fuel threshold,
  stability under more fuel; no default value is ever returned).
* `historical_terminates`: some fuel returns a value.
* `historical_agrees`: the returned pair equals the answer of the cyclic program `chakravala`.
* `historical_saves`: u <= T for the first raw time T >= 1 with k = 1, and u < T exactly when a shortcut is used;
  the historical method checks u raw states, the cyclic method needs T (T - u fewer transitions). Transition
  counts only; not a statement about running time.
`fund_unique`: two fundamental solutions are equal.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaHistorical

namespace GanitaPramana.ChakravalaHistoricalAlg
open GanitaPramana.Chakravala GanitaPramana.ChakravalaLink GanitaPramana.ChakravalaRuns
  GanitaPramana.ChakravalaProgram GanitaPramana.PellFundamental GanitaPramana.ChakravalaHistorical

/-- The executable loop on states. -/
def histLoop (n : ℤ) : State → ℕ → Option (ℤ × ℤ)
  | _, 0 => none
  | s, f + 1 => if Eligible s.k then some (shortcutValue n s) else histLoop n (step n (choose n s) s) f

/-- The historical chakravala with a step budget. -/
def historical (n : ℤ) (fuel : ℕ) : Option (ℤ × ℤ) := histLoop n (rawRun n 1) fuel

/-- The same scan, indexed by raw time (for proofs). -/
def histScan (n : ℤ) : ℕ → ℕ → Option (ℤ × ℤ)
  | _, 0 => none
  | t, f + 1 => if Eligible (rawRun n t).k then some (shortcutValue n (rawRun n t)) else histScan n (t + 1) f

theorem loop_eq (n : ℤ) : ∀ (f t : ℕ), 1 ≤ t → histLoop n (rawRun n t) f = histScan n t f
  | 0, _, _ => rfl
  | f + 1, t, ht => by
    simp only [histLoop, histScan]
    have hm : rawM n t = choose n (rawRun n t) := by
      unfold rawM
      rw [ite_eq_right (show ¬t = 0 by omega)]
    rw [← hm, ← rawRun_succ, loop_eq n f (t + 1) (by omega)]

theorem histScan_some (n : ℤ) : ∀ (f t : ℕ) (p : ℤ × ℤ), histScan n t f = some p →
    ∃ u, t ≤ u ∧ u < t + f ∧ Eligible (rawRun n u).k ∧
      (∀ v, t ≤ v → v < u → ¬ Eligible (rawRun n v).k) ∧ p = shortcutValue n (rawRun n u)
  | 0, t, p, h => by simp [histScan] at h
  | f + 1, t, p, h => by
    simp only [histScan] at h
    by_cases he : Eligible (rawRun n t).k
    · rw [ite_eq_left he] at h
      exact ⟨t, le_rfl, by omega, he, fun v hv1 hv2 => absurd hv2 (by omega), (Option.some.inj h).symm⟩
    · rw [ite_eq_right he] at h
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := histScan_some n f (t + 1) p h
      refine ⟨u, by omega, by omega, h3, ?_, h5⟩
      intro v hv1 hv2
      rcases (show v = t ∨ t + 1 ≤ v by omega) with rfl | hv
      · exact he
      · exact h4 v hv hv2

theorem histScan_reach (n : ℤ) : ∀ (f t u : ℕ), t ≤ u → u < t + f → Eligible (rawRun n u).k →
    ∃ p, histScan n t f = some p
  | 0, t, u, h1, h2, _ => absurd h2 (by omega)
  | f + 1, t, u, h1, h2, hel => by
    simp only [histScan]
    by_cases he : Eligible (rawRun n t).k
    · rw [ite_eq_left he]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right he]
      have hne : u ≠ t := fun h => he (h ▸ hel)
      exact histScan_reach n f (t + 1) u (by omega) (by omega) hel

/-! ### Correctness -/

theorem historical_correct (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (fuel : ℕ) (p : ℤ × ℤ)
    (h : historical n fuel = some p) :
    ∃ hp : p.1 ^ 2 - n * p.2 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk p.1 p.2 hp) := by
  unfold historical at h
  rw [loop_eq n fuel 1 le_rfl] at h
  obtain ⟨u, hu1, -, hel, hfirst, hp⟩ := histScan_some n fuel 1 p h
  subst hp
  exact historical_fundamental n hn hsq _ _ (rawRun_admissible n hn hsq) u hu1 hel hfirst

/-- Two first eligible times coincide. -/
theorem first_unique (X : ℕ → State) (u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (he : Eligible (X u).k) (he' : Eligible (X u').k)
    (hf : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) (hf' : ∀ v, 1 ≤ v → v < u' → ¬ Eligible (X v).k) :
    u = u' := by
  rcases lt_trichotomy u u' with hl | heq | hg
  · exact absurd he (hf' u hu hl)
  · exact heq
  · exact absurd he' (hf u' hu' hg)

/-- Exact fuel threshold: with u the first eligible raw time, the program returns the shortcut value at u for
every fuel >= u, and `none` for every fuel < u. -/
theorem historical_value (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ u, 1 ≤ u ∧ Eligible (rawRun n u).k ∧ (∀ v, 1 ≤ v → v < u → ¬ Eligible (rawRun n v).k) ∧
      (∀ fuel, u ≤ fuel → historical n fuel = some (shortcutValue n (rawRun n u))) ∧
      (∀ fuel, fuel < u → historical n fuel = none) := by
  obtain ⟨u, hu1, hel, hfirst, -⟩ := first_eligible n hn hsq _ _ (rawRun_admissible n hn hsq)
  refine ⟨u, hu1, hel, hfirst, ?_, ?_⟩
  · intro fuel hfu
    unfold historical
    rw [loop_eq n fuel 1 le_rfl]
    obtain ⟨p, hp⟩ := histScan_reach n fuel 1 u hu1 (by omega) hel
    obtain ⟨u', h1, -, h3, h4, h5⟩ := histScan_some n fuel 1 p hp
    have hu' : u' = u := first_unique _ u' u h1 hu1 h3 hel h4 hfirst
    rw [hp, h5, hu']
  · intro fuel hfu
    unfold historical
    rw [loop_eq n fuel 1 le_rfl]
    cases hh : histScan n 1 fuel with
    | none => rfl
    | some p =>
      obtain ⟨u', h1, h2, h3, -, -⟩ := histScan_some n fuel 1 p hh
      exact absurd h3 (hfirst u' h1 (by omega))

theorem historical_terminates (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ fuel p, historical n fuel = some p := by
  obtain ⟨u, -, -, -, hval, -⟩ := historical_value n hn hsq
  exact ⟨u, _, hval u le_rfl⟩

/-! ### Agreement with the cyclic program -/

/-- Two fundamental solutions are equal. -/
theorem fund_unique {n : ℤ} (hn : 0 < n) {x y x' y' : ℤ} (h : x ^ 2 - n * y ^ 2 = 1)
    (h' : x' ^ 2 - n * y' ^ 2 = 1) (hf : Pell.IsFundamental (Pell.Solution₁.mk x y h))
    (hf' : Pell.IsFundamental (Pell.Solution₁.mk x' y' h')) : x = x' ∧ y = y' := by
  have h1 := hf.2.2 hf'.1
  have h2 := hf'.2.2 hf.1
  rw [Pell.Solution₁.x_mk, Pell.Solution₁.x_mk] at h1 h2
  have hy0 : 0 < y := by have := hf.2.1; rwa [Pell.Solution₁.y_mk] at this
  have hy0' : 0 < y' := by have := hf'.2.1; rwa [Pell.Solution₁.y_mk] at this
  have hx : x = x' := le_antisymm h1 h2
  subst hx
  have hyy : n * (y ^ 2 - y' ^ 2) = 0 := by linear_combination h' - h
  have hd : y ^ 2 - y' ^ 2 = 0 := by
    rcases mul_eq_zero.mp hyy with h0 | h0
    · exact absurd h0 hn.ne'
    · exact h0
  have hf2 : (y - y') * (y + y') = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hf2 with h0 | h0
  · exact ⟨rfl, by linarith⟩
  · exfalso
    linarith

/-- The historical program returns the same pair as the cyclic program `chakravala`. -/
theorem historical_agrees (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (fuel : ℕ) (p : ℤ × ℤ)
    (h : historical n fuel = some p) :
    ∃ fuel', (chakravala n fuel' (startState n)).a = p.1 ∧ (chakravala n fuel' (startState n)).b = p.2 ∧
      (chakravala n fuel' (startState n)).k = 1 := by
  obtain ⟨f, hc, hk, hfc, -⟩ := chakravala_fundamental n hn hsq
  obtain ⟨hp, hfp⟩ := historical_correct n hn hsq fuel p h
  have := fund_unique (by linarith) hc hp hfc hfp
  exact ⟨f, this.1, this.2, hk⟩

/-! ### Transition counts on the deterministic run -/

/-- With u the first eligible raw time and T the first raw time >= 1 with k = 1: the program needs exactly
fuel u, u <= T, and u < T exactly when a shortcut is applied. -/
theorem historical_saves (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ u T : ℕ, 1 ≤ u ∧ 1 ≤ T ∧ (rawRun n T).k = 1 ∧ (∀ v, 1 ≤ v → v < T → (rawRun n v).k ≠ 1) ∧
      u ≤ T ∧ (u < T ↔ (rawRun n u).k ≠ 1) ∧
      (∀ fuel, u ≤ fuel → historical n fuel = some (shortcutValue n (rawRun n u))) ∧
      (∀ fuel, fuel < u → historical n fuel = none) := by
  obtain ⟨u, T, hu1, hel, hfirst, hT1, hTk, hmin, huT, hiff, -⟩ :=
    historical_run n hn hsq _ _ (rawRun_admissible n hn hsq)
  obtain ⟨u', hu1', hel', hfirst', hval, hnone⟩ := historical_value n hn hsq
  have hu : u' = u := first_unique _ u' u hu1' hu1 hel' hel hfirst' hfirst
  subst hu
  exact ⟨u', T, hu1', hT1, hTk, hmin, huT, hiff, hval, hnone⟩

end GanitaPramana.ChakravalaHistoricalAlg

/-
Explicit fuel bounds and a total computable interface for the historical chakravala.
Author: codebydaksh

Candidate extension. Imports ChakravalaHistoricalAlg; changes no existing module.

`ChakravalaHalting3.halts_general` (compiled, ties allowed) gives |k| = 1 within (box n).card + 1 steps, and
`box_card` evaluates (box n).card = 2 n^3.
Historical bound: k = +-1 is eligible, so the first eligible time u satisfies u <= 2 n^3 + 1 (`first_le_histFuel`).
  The same bound holds for every admissible run, whatever its tie-breaks (`adm_pm1_bound`,
  `adm_first_le_histFuel`).
Ordinary bound (kept): `raw_one_bound` doubles the time with `ChakravalaProgramAll.periodic` (k(T) = -1 gives
  k(2T) = 1), so the first k = 1 time is at most 4 n^3 + 2.
Total interface: `historicalSolve n` takes no fuel. On valid input (n > 1 and n not a perfect square, tested with the
  same integer square root `isqrt` the program uses) it runs `historical n (2 n^3 + 1)` and returns the fundamental
  solution (`solve_correct`). On invalid input (n <= 1, or n a perfect square) it returns none
  (`solve_none_small`, `solve_none_square`).
The bounds are sufficient, not tight (n = 61: u = 2). The loop stops at u, so it never performs the permitted
  steps beyond u; computing and passing the fuel number itself still has a (small) cost.
Added 2026-12-09; revised 2026-12-09 (historical bound 2 n^3 + 1, admissible runs, historicalSolve); not yet compiled.
-/
import GanitaPramana.ChakravalaHistoricalAlg

namespace GanitaPramana.ChakravalaFuel
open GanitaPramana.Chakravala GanitaPramana.ChakravalaLink GanitaPramana.ChakravalaRuns
  GanitaPramana.ChakravalaProgram GanitaPramana.ChakravalaProgramAll GanitaPramana.ChakravalaHistorical
  GanitaPramana.ChakravalaHistoricalAlg

/-- The closed-form fuel. -/
def fuelBound (n : ℤ) : ℕ := 4 * n.toNat ^ 3 + 2

theorem toNat_cast1 (a : ℕ) : ((a : ℤ) + 1 - 1).toNat = a := by
  rw [add_sub_cancel_right] <;> rfl

theorem toNat_cast2 (a : ℕ) : (2 * (a : ℤ) + 1 - 1).toNat = 2 * a := by
  rw [add_sub_cancel_right, show (2 * (a : ℤ)) = ((2 * a : ℕ) : ℤ) by norm_num] <;> rfl

theorem box_card (a : ℕ) : (ChakravalaHalting2.box (a : ℤ)).card = 2 * a ^ 3 := by
  simp only [ChakravalaHalting2.box, Finset.card_product, Int.card_Icc]
  rw [toNat_cast1, toNat_cast2]
  ring

theorem fuel_eq (n : ℤ) (hn : 0 ≤ n) : 2 * ((ChakravalaHalting2.box n).card + 1) = fuelBound n := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [box_card]
  show 2 * (2 * a ^ 3 + 1) = 4 * ((a : ℤ)).toNat ^ 3 + 2
  rw [show ((a : ℤ)).toNat = a from rfl]
  ring

/-- The raw run reaches k = 1 or k = -1 within (box n).card + 1 steps (ties allowed). -/
theorem raw_pm1_bound (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ T, 1 ≤ T ∧ T ≤ (ChakravalaHalting2.box n).card + 1 ∧
      ((rawRun n T).k = 1 ∨ (rawRun n T).k = -1) := by
  have hb : ∀ t, BestIn n (rawRun n t) (rawM n t) := fun t => (raw_inv n hn hsq t).2
  obtain ⟨t, htlt, ht⟩ := ChakravalaHalting3.halts_general n
    (fun t => (|(rawRun n t).k|, rawM n t, |(rawRun n (t + 1)).k|))
    (run_reduced0 n hn hsq (rawRun n) (rawM n) rfl hb (fun t => rawRun_succ n t))
    (by show |(rawRun n 0).k| = 1; simp [rawRun])
    (fun t => run_succ n hn hsq (rawRun n) (rawM n) rfl hb (fun t => rawRun_succ n t) t)
  have ht' : |(rawRun n (t + 1)).k| = 1 := ht
  exact ⟨t + 1, by omega, by omega, (abs_eq zero_le_one).mp ht'⟩

/-- The raw run reaches k = 1 within 2 ((box n).card + 1) steps. -/
theorem raw_one_bound (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ T, 1 ≤ T ∧ T ≤ 2 * ((ChakravalaHalting2.box n).card + 1) ∧ (rawRun n T).k = 1 := by
  obtain ⟨T, hT1, hTb, hk⟩ := raw_pm1_bound n hn hsq
  rcases hk with hk | hk
  · exact ⟨T, hT1, by omega, hk⟩
  · obtain ⟨-, hp⟩ := periodic n hn hsq T hT1 (-1) (Or.inr rfl) hk (T - 1)
    have e1 : T + (T - 1) + 1 = T + T := by omega
    have e2 : T - 1 + 1 = T := by omega
    rw [e1, e2, hk] at hp
    refine ⟨T + T, by omega, by omega, ?_⟩
    rw [hp]
    norm_num

/-- The first eligible time is at most 4 n^3 + 2. -/
theorem first_le_fuel (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (u : ℕ)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (rawRun n v).k) : u ≤ fuelBound n := by
  obtain ⟨T, hT1, hTb, hk⟩ := raw_one_bound n hn hsq
  rw [fuel_eq n (by omega)] at hTb
  by_contra hlt
  exact hfirst T hT1 (by omega) (Or.inl hk)

/-! ### The historical bound 2 n^3 + 1 -/

/-- The historical fuel. -/
def histFuel (n : ℤ) : ℕ := 2 * n.toNat ^ 3 + 1

theorem histFuel_eq (n : ℤ) (hn : 0 ≤ n) : (ChakravalaHalting2.box n).card + 1 = histFuel n := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [box_card]
  show 2 * a ^ 3 + 1 = 2 * ((a : ℤ)).toNat ^ 3 + 1
  rw [show ((a : ℤ)).toNat = a from rfl]

/-- The first eligible time of the program is at most 2 n^3 + 1 (k = +-1 is eligible). -/
theorem first_le_histFuel (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (u : ℕ)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (rawRun n v).k) : u ≤ histFuel n := by
  obtain ⟨T, hT1, hTb, hk⟩ := raw_pm1_bound n hn hsq
  rw [histFuel_eq n (by omega)] at hTb
  by_contra hlt
  apply hfirst T hT1 (by omega)
  rcases hk with hk | hk
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)

/-- Any admissible run (any tie-breaks) reaches k = +-1 within (box n).card + 1 steps. -/
theorem adm_pm1_bound (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) :
    ∃ T, 1 ≤ T ∧ T ≤ (ChakravalaHalting2.box n).card + 1 ∧ ((X T).k = 1 ∨ (X T).k = -1) := by
  obtain ⟨h0, hb, hs⟩ : X 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (X t) (M t)) ∧
      (∀ t, X (t + 1) = step n (M t) (X t)) := hX
  obtain ⟨t, htlt, ht⟩ := ChakravalaHalting3.halts_general n
    (fun t => (|(X t).k|, M t, |(X (t + 1)).k|))
    (run_reduced0 n hn hsq X M h0 hb hs)
    (by show |(X 0).k| = 1; rw [h0]; simp)
    (fun t => run_succ n hn hsq X M h0 hb hs t)
  have ht' : |(X (t + 1)).k| = 1 := ht
  exact ⟨t + 1, by omega, by omega, (abs_eq zero_le_one).mp ht'⟩

/-- The first eligible time of any admissible run is at most 2 n^3 + 1. -/
theorem adm_first_le_histFuel (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (hX : Admissible n X M) (u : ℕ)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) : u ≤ histFuel n := by
  obtain ⟨T, hT1, hTb, hk⟩ := adm_pm1_bound n hn hsq X M hX
  rw [histFuel_eq n (by omega)] at hTb
  by_contra hlt
  apply hfirst T hT1 (by omega)
  rcases hk with hk | hk
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)

/-- With fuel 2 n^3 + 1 the historical chakravala returns the fundamental solution. -/
theorem historical_total_hist (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ p, historical n (histFuel n) = some p ∧
      ∃ h : p.1 ^ 2 - n * p.2 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk p.1 p.2 h) := by
  obtain ⟨u, hu1, hel, hfirst, hsome, -⟩ := historical_value n hn hsq
  refine ⟨shortcutValue n (rawRun n u), hsome _ (first_le_histFuel n hn hsq u hfirst), ?_⟩
  exact historical_fundamental n hn hsq _ _ (rawRun_admissible n hn hsq) u hu1 hel hfirst

/-! ### The total interface -/

/-- A perfect square passes the integer-square-root test. -/
theorem isqrt_sq (n x : ℤ) (h : x ^ 2 = n) : ((isqrt n.toNat : ℕ) : ℤ) ^ 2 = n := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x ^ 2 = ((a * a : ℕ) : ℤ) := by
    rcases le_or_gt 0 x with hx | hx
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      exact ⟨a, by push_cast; ring⟩
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by linarith : (0 : ℤ) ≤ -x)
      refine ⟨a, ?_⟩
      push_cast
      rw [← ha]
      ring
  subst h
  rw [ha, show (((a * a : ℕ) : ℤ)).toNat = a * a from rfl]
  show ((Nat.sqrt (a * a) : ℕ) : ℤ) ^ 2 = ((a * a : ℕ) : ℤ)
  rw [Nat.sqrt_eq]
  push_cast
  ring

/-- The historical chakravala without a fuel argument. Valid input: n > 1 and n not a perfect square. Invalid
input returns none. -/
def historicalSolve (n : ℤ) : Option (ℤ × ℤ) :=
  if 1 < n ∧ ((isqrt n.toNat : ℕ) : ℤ) ^ 2 ≠ n then historical n (histFuel n) else none

/-- On valid input it returns the fundamental solution. -/
theorem solve_correct (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ p, historicalSolve n = some p ∧
      ∃ h : p.1 ^ 2 - n * p.2 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk p.1 p.2 h) := by
  unfold historicalSolve
  rw [if_pos (show (1 < n ∧ ((isqrt n.toNat : ℕ) : ℤ) ^ 2 ≠ n) from ⟨hn, hsq _⟩)]
  exact historical_total_hist n hn hsq

/-- n <= 1 returns none. -/
theorem solve_none_small (n : ℤ) (hn : n ≤ 1) : historicalSolve n = none := by
  unfold historicalSolve
  rw [if_neg (show ¬ (1 < n ∧ ((isqrt n.toNat : ℕ) : ℤ) ^ 2 ≠ n) from fun hc => absurd hc.1 (by omega))]

/-- A perfect square returns none. -/
theorem solve_none_square (n x : ℤ) (h : x ^ 2 = n) : historicalSolve n = none := by
  unfold historicalSolve
  rw [if_neg (show ¬ (1 < n ∧ ((isqrt n.toNat : ℕ) : ℤ) ^ 2 ≠ n) from fun hc => hc.2 (isqrt_sq n x h))]

/-- The total executable interface: with fuel 4 n^3 + 2 the historical chakravala returns the fundamental
solution, for every non-square n > 1. -/
theorem historical_total (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ p, historical n (fuelBound n) = some p ∧
      ∃ h : p.1 ^ 2 - n * p.2 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk p.1 p.2 h) := by
  obtain ⟨u, hu1, hel, hfirst, hsome, -⟩ := historical_value n hn hsq
  refine ⟨shortcutValue n (rawRun n u), hsome _ (first_le_fuel n hn hsq u hfirst), ?_⟩
  exact historical_fundamental n hn hsq _ _ (rawRun_admissible n hn hsq) u hu1 hel hfirst

end GanitaPramana.ChakravalaFuel

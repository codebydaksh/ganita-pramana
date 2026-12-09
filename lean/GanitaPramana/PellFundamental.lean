/-
Track A, reviewer form: the program's answer is Mathlib's fundamental solution of Pell's equation.
Author: codebydaksh

`PellMin.chakravala_least` proves minimality with our own definitions. Here the result is restated so that a reader
only has to trust Mathlib's definition `Pell.IsFundamental` (Mathlib.NumberTheory.Pell): a solution with x > 1,
y > 0 whose x is least among all solutions with x > 1.
* `chak_stop`, `chak_more_fuel`: once k = 1 the program returns its state unchanged, so any larger fuel gives
  the same answer.
* `chak_a_nonneg`: the returned a is >= 0.
* `chakravala_fundamental`: for every non-square n > 1 there is a fuel with k = 1, the returned (a, b) solves
  a^2 - n b^2 = 1, `Pell.IsFundamental (Pell.Solution₁.mk a b _)` holds, and every larger fuel gives the same
  answer. Stated for n alone (r = isqrt n is supplied here).
Added 2026-12-08; subsequently compiled successfully.
-/
import GanitaPramana.PellMin
import Mathlib.NumberTheory.Pell

namespace GanitaPramana.PellFundamental
open GanitaPramana.Chakravala GanitaPramana.PellMin

/-- At k = 1 the program stops and returns its state, for any fuel. -/
theorem chak_stop (n : ℤ) : ∀ (f : ℕ) (s : State), s.k = 1 → chakravala n f s = s
  | 0, _, _ => rfl
  | f + 1, s, h => by rw [ChakravalaProgram.chak_succ, ite_eq_left h]

/-- If the program has stopped (k = 1) with fuel f, then fuel f + g gives the same answer. -/
theorem chak_more_fuel (n : ℤ) : ∀ (f g : ℕ) (s : State), (chakravala n f s).k = 1 →
    chakravala n (f + g) s = chakravala n f s
  | 0, g, s, h => by
    have h0 : chakravala n 0 s = s := rfl
    rw [h0] at h ⊢
    rw [Nat.zero_add]
    exact chak_stop n g s h
  | f + 1, g, s, h => by
    rw [show f + 1 + g = (f + g) + 1 by omega, ChakravalaProgram.chak_succ, ChakravalaProgram.chak_succ]
    rw [ChakravalaProgram.chak_succ] at h
    by_cases hk : s.k = 1
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      rw [ite_eq_right hk] at h
      exact chak_more_fuel n f g _ h

/-- The returned a is never negative (the program keeps |a|, |b|). -/
theorem chak_a_nonneg (n : ℤ) : ∀ (f : ℕ) (s : State), 0 ≤ s.a → 0 ≤ (chakravala n f s).a
  | 0, _, h => h
  | f + 1, s, h => by
    rw [ChakravalaProgram.chak_succ]
    by_cases hk : s.k = 1
    · rw [ite_eq_left hk]; exact h
    · rw [ite_eq_right hk]
      exact chak_a_nonneg n f _ (Nat.cast_nonneg _)

/-- Track A in Mathlib's terms. For every non-square n > 1, the program `chakravala` stops (k = 1) with a
solution (a, b) of a^2 - n b^2 = 1 that is Mathlib's fundamental solution, and more fuel changes nothing. -/
theorem chakravala_fundamental (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ (fuel : ℕ) (h : (chakravala n fuel (startState n)).a ^ 2 -
        n * (chakravala n fuel (startState n)).b ^ 2 = 1),
      (chakravala n fuel (startState n)).k = 1 ∧
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) ∧
      ∀ g : ℕ, chakravala n (fuel + g) (startState n) = chakravala n fuel (startState n) := by
  obtain ⟨hr1', hr2⟩ := ChakravalaProgram.isqrt_bounds n (by linarith)
  have hr1 : ((isqrt n.toNat : ℕ) : ℤ) ^ 2 < n := lt_of_le_of_ne hr1' (hsq _)
  obtain ⟨fuel, hk, hsol, hb, hmin⟩ := chakravala_least n ((isqrt n.toNat : ℕ) : ℤ) hn hsq hr1 hr2
  have ha0 : 0 ≤ (chakravala n fuel (startState n)).a :=
    chak_a_nonneg n fuel _ (ChakravalaProgram.a0_best n hn).1.le
  have hn0 : (0 : ℤ) < n := by linarith
  refine ⟨fuel, hsol, hk, ⟨?_, ?_, ?_⟩, fun g => chak_more_fuel n fuel g _ hk⟩
  · rw [Pell.Solution₁.x_mk]
    nlinarith [mul_pos hn0 (pow_pos hb 2)]
  · rw [Pell.Solution₁.y_mk]
    exact hb
  · intro c hc
    rw [Pell.Solution₁.x_mk]
    have hc2 := c.prop
    have hy : c.y ≠ 0 := by
      intro h0
      rw [h0] at hc2
      nlinarith
    have hy' : 0 < |c.y| := abs_pos.mpr hy
    have hb' := hmin c.x |c.y| hy' (by rw [sq_abs]; exact hc2)
    have hb2 : (chakravala n fuel (startState n)).b ^ 2 ≤ c.y ^ 2 := by
      rw [← sq_abs c.y]
      nlinarith [mul_le_mul hb' hb' hb.le (abs_nonneg c.y)]
    have ha2 : (chakravala n fuel (startState n)).a ^ 2 ≤ c.x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hb2 hn0.le]
    nlinarith

end GanitaPramana.PellFundamental

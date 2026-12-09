/-
Module 3, part 8: the solution the program returns is non-trivial (b <> 0).
Author: codebydaksh

`raw_b_ne`: after the first step, b is never 0. If a step gave b' = 0, then a + b m = 0; since a and b have the
same sign and m > 0, this forces a = b = 0, which is impossible because a and b have no common factor.
`chakravala_solves`: for every non-square n > 1, the program stops with k = 1, a^2 - n b^2 = 1 and b <> 0:
a genuine solution of Pell's equation (not the trivial 1^2 - n 0^2 = 1).
Minimality and fundamentality are established in PellMin and PellFundamental. Added 2026-12-08; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaProgramAll

namespace GanitaPramana.ChakravalaNontrivial
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaChoose GanitaPramana.ChakravalaProgram GanitaPramana.ChakravalaProgramAll

theorem raw_b_ne (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (t : ℕ) : (rawRun n (t + 1)).b ≠ 0 := by
  obtain ⟨⟨_, hab, _, hs⟩, hb⟩ := raw_inv n hn hsq t
  have hm : 0 < rawM n t := hb.1
  have e2 : (rawRun n (t + 1)).b * (rawRun n t).k = (rawRun n t).a + (rawRun n t).b * rawM n t := by
    rw [rawRun_succ]
    exact Int.ediv_mul_cancel hb.2.1
  intro h0
  rw [h0, zero_mul] at e2
  have hm1 : (1 : ℤ) ≤ rawM n t := by omega
  have hzero : (rawRun n t).a = 0 ∧ (rawRun n t).b = 0 := by
    rcases hs with ⟨ha, hbb⟩ | ⟨ha, hbb⟩
    · have := mul_le_mul_of_nonneg_left hm1 hbb
      constructor <;> nlinarith
    · have := mul_le_mul_of_nonpos_left hm1 hbb
      constructor <;> nlinarith
  rw [hzero.1, hzero.2] at hab
  exact not_isCoprime_zero_zero hab

/-- The program returns a genuine solution: k = 1, a^2 - n b^2 = 1, and b <> 0. -/
theorem chakravala_solves (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ fuel, (chakravala n fuel (startState n)).k = 1 ∧
      (chakravala n fuel (startState n)).a ^ 2 - n * (chakravala n fuel (startState n)).b ^ 2 = 1 ∧
      (chakravala n fuel (startState n)).b ≠ 0 := by
  obtain ⟨T, hT0, hTk⟩ := raw_reaches_plus1 n hn hsq
  obtain ⟨j, hj1, hj, hjk⟩ := chak_track n hn hsq T 1 le_rfl
  have hk1 : (rawRun n j).k = 1 :=
    hjk ⟨T - 1, by omega, by rw [show 1 + (T - 1) = T by omega]; exact hTk⟩
  have hv := (raw_inv n hn hsq j).1.1
  unfold Valid at hv
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hbne := raw_b_ne n hn hsq j'
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [← start_eq n hn, hj]; exact hk1
  · rw [← start_eq n hn, hj]
    show ((rawRun n (j' + 1)).a.natAbs : ℤ) ^ 2 - n * ((rawRun n (j' + 1)).b.natAbs : ℤ) ^ 2 = 1
    rw [Int.natAbs_sq, Int.natAbs_sq, hv, hk1]
  · rw [← start_eq n hn, hj]
    show ((rawRun n (j' + 1)).b.natAbs : ℤ) ≠ 0
    exact_mod_cast Int.natAbs_ne_zero.mpr hbne

end GanitaPramana.ChakravalaNontrivial

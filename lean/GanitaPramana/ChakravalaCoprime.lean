/-
Module 3, second file: why Bhaskara needs only one divisibility test.
Author: codebydaksh

Proved here, for every n and every run:
  * `cross`: after a step, b' a - a' b = 1.
  * `coprime_step`: so the new a and b have no common factor.
  * `coprime_b_k`: if a and b have no common factor, b has none with k = a^2 - n b^2.
  * `run2_invariant`: along any run in which each step only checks k | a + b m, the equation holds
    and a, b stay coprime; so b stays prime to k, and the other two divisions are always exact.
  * `chakravala_correct`: started at (a, 1, a^2 - n), a run that reaches k = 1 has solved Pell's equation.
Still open: termination of Bhaskara's two-sided rule, and minimality (Tracks A and B).
Uses Mathlib. Added 2026-12-07; subsequently compiled successfully.
-/
import GanitaPramana.Chakravala

namespace GanitaPramana.ChakravalaCoprime
open GanitaPramana.Chakravala

theorem cross (n m : ℤ) (s : State) (hv : Valid n s) (hk : s.k ≠ 0)
    (h1 : s.k ∣ s.a * m + n * s.b) (h2 : s.k ∣ s.a + s.b * m) :
    (step n m s).b * s.a - (step n m s).a * s.b = 1 := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  simp only [step]
  rw [hx, hy, Int.mul_ediv_cancel_left _ hk, Int.mul_ediv_cancel_left _ hk]
  unfold Valid at hv
  have : s.k * (y * s.a - x * s.b) = s.k * 1 := by
    linear_combination (-s.a) * hy + s.b * hx + hv
  exact mul_left_cancel₀ hk this

theorem coprime_step (n m : ℤ) (s : State) (hv : Valid n s) (hk : s.k ≠ 0)
    (h1 : s.k ∣ s.a * m + n * s.b) (h2 : s.k ∣ s.a + s.b * m) :
    IsCoprime (step n m s).a (step n m s).b :=
  ⟨-s.b, s.a, by linear_combination cross n m s hv hk h1 h2⟩

theorem coprime_b_k (n : ℤ) (s : State) (hv : Valid n s) (hab : IsCoprime s.a s.b) :
    IsCoprime s.b s.k := by
  obtain ⟨u, v, huv⟩ := hab
  unfold Valid at hv
  exact ⟨u ^ 2 * n * s.b + 2 * u * v * s.a + v ^ 2 * s.b, u ^ 2, by
    linear_combination (u * s.a + v * s.b + 1) * huv - u ^ 2 * hv⟩

/-- A run in which each step checks only Bhaskara's condition k | a + b m. -/
inductive Run2 (n : ℤ) : State → State → Prop
  | done (s : State) : Run2 n s s
  | next (s t : State) (m : ℤ) (hk : s.k ≠ 0) (h2 : s.k ∣ s.a + s.b * m)
      (rest : Run2 n (step n m s) t) : Run2 n s t

theorem run2_invariant (n : ℤ) {s t : State} (r : Run2 n s t) (hv : Valid n s)
    (hab : IsCoprime s.a s.b) : Valid n t ∧ IsCoprime t.a t.b := by
  induction r with
  | done s => exact ⟨hv, hab⟩
  | next s t m hk h2 rest ih =>
    have hbk := coprime_b_k n s hv hab
    obtain ⟨h3, h1⟩ := divides_of_coprime n s.a s.b m s.k hv hbk h2
    exact ih (step_invariant n m s hv hk h1 h2 h3) (coprime_step n m s hv hk h1 h2)

theorem chakravala_correct (n a : ℤ) {t : State} (r : Run2 n ⟨a, 1, a ^ 2 - n⟩ t) (h : t.k = 1) :
    t.a ^ 2 - n * t.b ^ 2 = 1 := by
  have hv := (run2_invariant n r (start_valid n a) isCoprime_one_right).1
  unfold Valid at hv
  rw [hv, h]

end GanitaPramana.ChakravalaCoprime

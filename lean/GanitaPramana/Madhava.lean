/-
Module 5: Madhava's series for pi with end corrections (antya-samskara)
Source: Yuktidipika on Tantrasangraha 2.271-274 (second correction), 2.295-296 (third).
Author: codebydaksh

Madhava: pi/4 ~ S(n) + (-1)^n F(n), with S(n) = 1 - 1/3 + ... + (-1)^(n-1)/(2n-1) and
  F1 n = 1/(4n),  F2 n = n/(4n^2+1),  F3 n = (n^2+1)/(n(4n^2+5)).

We prove the exact step identities that explain why the corrections work so well:
with p = 2n+1, successive estimates differ by (-1)^n times
  -1/(p^3 - p)                         for F1,
  4/(p^5 + 4p)                         for F2,
  -36/(p^7 + 7p^5 + 28p^3 - 36p)       for F3.
So the error shrinks like 1/n^3, 1/n^5 and 1/n^7, against 1/n for the bare series.

Uses Mathlib (field_simp, ring). Stated over the rationals only; the theorem that the estimates
converge to pi/4 (via Mathlib's Leibniz series) is the next target, not claimed here.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GanitaPramana.Madhava

def S : ℕ → ℚ
  | 0 => 0
  | n + 1 => S n + (-1 : ℚ) ^ n / (2 * (n : ℚ) + 1)

def F1 (n : ℕ) : ℚ := 1 / (4 * (n : ℚ))
def F2 (n : ℕ) : ℚ := (n : ℚ) / (4 * (n : ℚ) ^ 2 + 1)
def F3 (n : ℕ) : ℚ := ((n : ℚ) ^ 2 + 1) / ((n : ℚ) * (4 * (n : ℚ) ^ 2 + 5))

/-- Madhava's corrected estimate of pi/4 after n terms. -/
def M (F : ℕ → ℚ) (n : ℕ) : ℚ := S n + (-1 : ℚ) ^ n * F n

/-- Successive estimates differ by (-1)^n (1/p - F n - F (n+1)), p = 2n+1. -/
theorem M_step (F : ℕ → ℚ) (n : ℕ) :
    M F (n + 1) - M F n = (-1 : ℚ) ^ n * (1 / (2 * (n : ℚ) + 1) - F n - F (n + 1)) := by
  simp only [M, S]
  ring

theorem step_F1 (n : ℕ) (hn : 0 < n) :
    1 / (2 * (n : ℚ) + 1) - F1 n - F1 (n + 1) = -1 / (4 * (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1)) := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp only [F1]
  push_cast
  field_simp
  ring

/-- With p = 2n+1 the F1 denominator is p^3 - p. -/
theorem F1_denominator (n : ℕ) :
    4 * (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) = (2 * (n : ℚ) + 1) ^ 3 - (2 * (n : ℚ) + 1) := by
  ring

theorem step_F2 (n : ℕ) :
    1 / (2 * (n : ℚ) + 1) - F2 n - F2 (n + 1) = 4 / ((2 * (n : ℚ) + 1) ^ 5 + 4 * (2 * (n : ℚ) + 1)) := by
  have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (n : ℚ) ^ 2 + 1) ≠ 0 := by positivity
  have h3 : (4 * ((n : ℚ) + 1) ^ 2 + 1) ≠ 0 := by positivity
  have h4 : ((2 * (n : ℚ) + 1) ^ 5 + 4 * (2 * (n : ℚ) + 1)) ≠ 0 := by positivity
  simp only [F2]
  push_cast
  field_simp
  ring

theorem step_F3 (n : ℕ) (hn : 0 < n) :
    (1 / (2 * (n : ℚ) + 1) - F3 n - F3 (n + 1)) *
      ((2 * (n : ℚ) + 1) ^ 7 + 7 * (2 * (n : ℚ) + 1) ^ 5 + 28 * (2 * (n : ℚ) + 1) ^ 3
        - 36 * (2 * (n : ℚ) + 1)) = -36 := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (n : ℚ) ^ 2 + 5) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h4 : (4 * ((n : ℚ) + 1) ^ 2 + 5) ≠ 0 := by positivity
  simp only [F3]
  push_cast
  field_simp
  ring

/-- Sanity check against the bare series: S 3 = 1 - 1/3 + 1/5. -/
theorem S_three : S 3 = 13 / 15 := by
  simp [S]
  norm_num

end GanitaPramana.Madhava

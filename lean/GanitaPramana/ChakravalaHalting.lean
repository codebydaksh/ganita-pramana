/-
Module 3, termination, part 1: the two lemmas at the heart of Bauval's halting proof.
Author: codebydaksh

Source: A. Bauval, "An elementary proof of the halting property for chakravala algorithm",
arXiv:1406.6809 (2014), refining A. A. Krishnaswami Ayyangar (1930). Proposition 1 and Theorem 3.

Notation. n > 0 is fixed. A step is (k, m, k') with k, k', m > 0, k^2 < n and m^2 - n = e k k', e = +1 or -1.
"m is best mod k": no positive x congruent to m mod k has |x^2 - n| smaller than |m^2 - n|
(this is Bhaskara's choice of m).

Proved here:
  * `best_iff` (Proposition 1): m is best mod k  iff  4 k'^2 + k^2 <= 4 n.
  * `successor_reduced` (Theorem 3): if (k, m, k') and (k', m', k'') are consecutive steps
    (k' divides m + m') and both are steps, then 4 k'^2 + k''^2 <= 4 n, i.e. m' is also best mod k''.
    So every step of the method can be run backwards; this is what makes the method a cycle.
Not yet here (part 2): the finiteness and predecessor argument that turns this into halting.
Uses Mathlib. Added 2026-12-07; subsequently compiled successfully. Statements checked by brute force for n <= 700.
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace GanitaPramana.ChakravalaHalting

/-- m is best mod k: Bhaskara's choice. -/
def Best (n k m : ℤ) : Prop :=
  0 < m ∧ ∀ x : ℤ, 0 < x → k ∣ x - m → |m ^ 2 - n| ≤ |x ^ 2 - n|

/-! ### The two arithmetic forms of "best": (2) 4k'^2 + k^2 <= 4n and (3) 2k' + e k <= 2m -/

theorem c3_of_c2 (n k k' m e : ℤ) (_hk : 0 < k) (_hk' : 0 < k') (hm : 0 < m)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') (h2 : 4 * k' ^ 2 + k ^ 2 ≤ 4 * n) :
    2 * k' + e * k ≤ 2 * m := by
  rcases he with rfl | rfl
  · by_contra hc
    push Not at hc
    have hsq := mul_self_lt_mul_self (by linarith : (0 : ℤ) ≤ 2 * m) hc
    nlinarith [hsq, h, h2]
  · by_contra hc
    push Not at hc
    have hsq := mul_self_lt_mul_self (by linarith : (0 : ℤ) ≤ 2 * m) hc
    nlinarith [hsq, h, h2]

theorem c2_of_c3 (n k k' m e : ℤ) (hk : 0 < k) (hk' : 0 < k') (hm : 0 < m) (hkn : k ^ 2 < n)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') (h3 : 2 * k' + e * k ≤ 2 * m) :
    4 * k' ^ 2 + k ^ 2 ≤ 4 * n := by
  rcases he with rfl | rfl
  · have hsq := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ 2 * k' + 1 * k) h3
    nlinarith [hsq, h]
  · -- need also k - 2k' <= 2m, which follows from k^2 < n = m^2 + k k'
    have hlow : -(2 * m) ≤ 2 * k' + -1 * k := by
      by_contra hc
      push Not at hc
      have h2m : 0 < 2 * k - m := by linarith
      nlinarith [mul_pos hm h2m, mul_pos hk hk', mul_pos hk (by linarith : (0 : ℤ) < k - 2 * m - 2 * k')]
    have hsq := sq_le_sq' hlow h3
    nlinarith [hsq, h]

/-! ### Proposition 1 -/

theorem c2_of_best (n k k' m e : ℤ) (hk : 0 < k) (hk' : 0 < k') (hkn : k ^ 2 < n)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') (hb : Best n k m) :
    4 * k' ^ 2 + k ^ 2 ≤ 4 * n := by
  obtain ⟨hm, hbest⟩ := hb
  apply c2_of_c3 n k k' m e hk hk' hm hkn he h
  have hkk : 0 < k * k' := mul_pos hk hk'
  rcases he with rfl | rfl
  · -- m^2 > n: compare with the lower neighbour m - k
    have hmk : k < m := by nlinarith [mul_pos hk hk']
    have hA : |m ^ 2 - n| = k * k' := by rw [h, one_mul, abs_of_pos hkk]
    have hx := hbest (m - k) (by linarith) ⟨-1, by ring⟩
    rw [hA] at hx
    by_contra hc
    push Not at hc
    have hlt : |(m - k) ^ 2 - n| < k * k' := by
      rw [abs_lt]; constructor <;> nlinarith [mul_lt_mul_of_pos_left hc hk, mul_pos hk (sub_pos.2 hmk)]
    linarith
  · -- m^2 < n: compare with the upper neighbour m + k
    have hA : |m ^ 2 - n| = k * k' := by
      rw [h, show -1 * k * k' = -(k * k') by ring, abs_neg, abs_of_pos hkk]
    have hx := hbest (m + k) (by linarith) ⟨1, by ring⟩
    rw [hA] at hx
    by_contra hc
    push Not at hc
    have hlt : |(m + k) ^ 2 - n| < k * k' := by
      rw [abs_lt]; constructor <;> nlinarith [mul_lt_mul_of_pos_left hc hk, mul_pos hk hm, mul_pos hk hk]
    linarith

theorem best_of_c2 (n k k' m e : ℤ) (hk : 0 < k) (hk' : 0 < k') (hm : 0 < m)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') (h2 : 4 * k' ^ 2 + k ^ 2 ≤ 4 * n) :
    Best n k m := by
  have h3 := c3_of_c2 n k k' m e hk hk' hm he h h2
  have hkk : 0 < k * k' := mul_pos hk hk'
  refine ⟨hm, fun x hx hdiv => ?_⟩
  obtain ⟨t, ht⟩ := hdiv
  rcases he with rfl | rfl
  · have hA : |m ^ 2 - n| = k * k' := by rw [h, one_mul, abs_of_pos hkk]
    rw [hA]
    rcases (show 0 ≤ t ∨ t < 0 by omega) with ht0 | ht0
    · -- x >= m: x^2 - n >= m^2 - n = k k'
      have hxm : m ≤ x := by nlinarith [mul_nonneg hk.le ht0]
      have := mul_self_le_mul_self hm.le hxm
      exact le_abs.mpr (Or.inl (by nlinarith))
    · -- x <= m - k: n - x^2 >= n - (m-k)^2 >= k k'
      have hxm : x ≤ m - k := by nlinarith [mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hk.le]
      have := mul_self_le_mul_self hx.le hxm
      have h3k := mul_le_mul_of_nonneg_left h3 hk.le
      exact le_abs.mpr (Or.inr (by nlinarith))
  · have hA : |m ^ 2 - n| = k * k' := by
      rw [h, show -1 * k * k' = -(k * k') by ring, abs_neg, abs_of_pos hkk]
    rw [hA]
    rcases (show t ≤ 0 ∨ 0 < t by omega) with ht0 | ht0
    · -- x <= m: n - x^2 >= n - m^2 = k k'
      have hxm : x ≤ m := by nlinarith [mul_le_mul_of_nonneg_left ht0 hk.le]
      have := mul_self_le_mul_self hx.le hxm
      exact le_abs.mpr (Or.inr (by nlinarith))
    · -- x >= m + k: x^2 - n >= (m+k)^2 - n >= k k'
      have hxm : m + k ≤ x := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ t by omega) hk.le]
      have := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ m + k) hxm
      have h3k := mul_le_mul_of_nonneg_left h3 hk.le
      exact le_abs.mpr (Or.inl (by nlinarith))

/-- Proposition 1 (Bauval): Bhaskara's "best" choice, in arithmetic form. -/
theorem best_iff (n k k' m e : ℤ) (hk : 0 < k) (hk' : 0 < k') (hm : 0 < m) (hkn : k ^ 2 < n)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') :
    Best n k m ↔ 4 * k' ^ 2 + k ^ 2 ≤ 4 * n :=
  ⟨c2_of_best n k k' m e hk hk' hkn he h, best_of_c2 n k k' m e hk hk' hm he h⟩

/-! ### Theorem 3: the successor of a step can be run backwards -/

theorem successor_reduced (n k k' k'' m m' l e e' : ℤ)
    (hk : 0 < k) (hk' : 0 < k') (hk'' : 0 < k'') (hm : 0 < m) (hm' : 0 < m') (_hkn : k ^ 2 < n)
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (h : m ^ 2 - n = e * k * k') (h' : m' ^ 2 - n = e' * k' * k'') (hsum : m + m' = k' * l)
    (h1 : 4 * k' ^ 2 + k ^ 2 ≤ 4 * n) (h2 : 4 * k'' ^ 2 + k' ^ 2 ≤ 4 * n) :
    4 * k' ^ 2 + k'' ^ 2 ≤ 4 * n := by
  -- easy cases
  rcases (show k' ≤ k'' ∨ k'' < k' by omega) with hc | hc
  · nlinarith [mul_le_mul hc hc hk'.le hk''.le]
  rcases (show k'' ≤ k ∨ k < k'' by omega) with hd | hd
  · nlinarith [mul_le_mul hd hd hk''.le hk.le]
  -- main case k < k'' < k'
  have hl : 0 < l := by
    by_contra hl; push Not at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hk'.le]
  -- l (m' - m) = e' k'' - e k
  have hid : l * (m' - m) = e' * k'' - e * k := by
    have hz : k' * (l * (m' - m) - (e' * k'' - e * k)) = 0 := by
      linear_combination (-(m' - m)) * hsum - h + h'
    have := (mul_eq_zero.mp hz).resolve_left hk'.ne'
    linarith
  have hA : 2 * m * l = k' * l ^ 2 - (e' * k'' - e * k) := by linear_combination l * hsum - hid
  have hB : 2 * m' * l = k' * l ^ 2 + (e' * k'' - e * k) := by linear_combination l * hsum + hid
  -- the first step is best: 2k' + e k <= 2m, times l
  have h3 := c3_of_c2 n k k' m e hk hk' hm he h h1
  have h3l := mul_le_mul_of_nonneg_right h3 hl.le
  have hk''n : k'' ^ 2 < n := by nlinarith
  -- it suffices to show 2k' + e' k'' <= 2m' (Proposition 1 for the reversed second step)
  apply c2_of_c3 n k'' k' m' e' hk'' hk' hm' hk''n he' (by linear_combination h')
  have hcases : l = 1 ∨ l = 2 ∨ 3 ≤ l := by omega
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · -- e = 1, e' = 1
    rcases hcases with rfl | rfl | hl3
    · nlinarith
    · nlinarith
    · by_contra hcon; push Not at hcon
      have hq : 0 ≤ k' * (l - 2) - k'' := by nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ l - 3) hk'.le]
      nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * k' + 1 * k'' - 2 * m') hl, mul_nonneg hl.le hq]
  · -- e = 1, e' = -1
    rcases hcases with rfl | rfl | hl3
    · nlinarith
    · nlinarith
    · by_contra hcon; push Not at hcon
      nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * k' + -1 * k'' - 2 * m') hl,
        mul_nonneg (by linarith : (0 : ℤ) ≤ l - 2) (add_pos (mul_pos hk' hl) hk'').le]
  · -- e = -1, e' = 1
    rcases hcases with rfl | rfl | hl3
    · nlinarith
    · nlinarith
    · by_contra hcon; push Not at hcon
      have hq : 0 ≤ k' * (l - 2) - k'' := by nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ l - 3) hk'.le]
      nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * k' + 1 * k'' - 2 * m') hl, mul_nonneg hl.le hq]
  · -- e = -1, e' = -1
    rcases hcases with rfl | rfl | hl3
    · nlinarith
    · nlinarith
    · by_contra hcon; push Not at hcon
      nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * k' + -1 * k'' - 2 * m') hl,
        mul_nonneg (by linarith : (0 : ℤ) ≤ l - 2) (add_pos (mul_pos hk' hl) hk'').le]

end GanitaPramana.ChakravalaHalting

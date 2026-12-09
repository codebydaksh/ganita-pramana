/-
Module 4 (continued): Narayana's folding for odd orders, Ganitakaumudi 14.41-42 (Dvivedi Part II, pp. 387-388)
Author: codebydaksh

Rows and columns are indexed by ZMod n. With m the middle index, the cell in row r and column c is
    a (r + c - m) + b (r - c + m),
where a is the mula sequence (written down the middle column, wrapping) and b the guna sequence
(the chadaka, folded over). This file proves, for every n:
  * every row and every column sums to (sum of a) + (sum of b);
  * if 2 is invertible mod n (n odd), the two main diagonals sum to (sum of a) + n * b m and
    n * a (-1 - m) + (sum of b), so all lines agree when both sequences have their middle term equal to
    their average (true for any arithmetic progression, as in Narayana's examples);
  * if 2 is invertible, different cells use different pairs of terms (so with a = 1..n and b = 0, n, ..., (n-1)n
    the entries are all different).
Uses Mathlib.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GanitaPramana.Folding

open Finset

variable {n : ℕ} [NeZero n]

/-- The folded square. -/
def fold (a b : ZMod n → ℕ) (m r c : ZMod n) : ℕ := a (r + c - m) + b (r - c + m)

theorem row_sum (a b : ZMod n → ℕ) (m r : ZMod n) :
    ∑ c, fold a b m r c = ∑ x, a x + ∑ x, b x := by
  unfold fold
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Fintype.sum_equiv ((Equiv.addLeft r).trans (Equiv.subRight m)) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv ((Equiv.subLeft r).trans (Equiv.addRight m)) _ _ (fun _ => rfl)

theorem col_sum (a b : ZMod n → ℕ) (m c : ZMod n) :
    ∑ r, fold a b m r c = ∑ x, a x + ∑ x, b x := by
  unfold fold
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Fintype.sum_equiv ((Equiv.addRight c).trans (Equiv.subRight m)) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv ((Equiv.subRight c).trans (Equiv.addRight m)) _ _ (fun _ => rfl)

omit [NeZero n] in
/-- For odd n, 2 is a unit in ZMod n. -/
theorem two_isUnit (hn : Odd n) : IsUnit (2 : ZMod n) := by
  obtain ⟨k, hk⟩ := hn
  refine isUnit_iff_exists_inv.mpr ⟨((k + 1 : ℕ) : ZMod n), ?_⟩
  have h : ((2 * (k + 1) : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by congr 1; omega
  push_cast at h ⊢
  rw [h, ZMod.natCast_self, zero_add]

/-- x ↦ 2x + t is a bijection when 2 is a unit. -/
noncomputable def doubleEquiv (h2 : IsUnit (2 : ZMod n)) (t : ZMod n) : ZMod n ≃ ZMod n :=
  Equiv.ofBijective (fun x => x + x + t)
    (Finite.injective_iff_bijective.mp (by
      intro x y hxy
      simp only [add_left_inj] at hxy
      have : (2 : ZMod n) * x = 2 * y := by rw [two_mul, two_mul]; exact hxy
      exact h2.mul_left_cancel this))

theorem sum_const' (v : ℕ) : ∑ _x : ZMod n, v = n * v := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Main diagonal (r = c). -/
theorem diag_sum (h2 : IsUnit (2 : ZMod n)) (a b : ZMod n → ℕ) (m : ZMod n) :
    ∑ r, fold a b m r r = ∑ x, a x + n * b m := by
  unfold fold
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Fintype.sum_equiv (doubleEquiv h2 (-m)) _ _ (fun r => by
      simp [doubleEquiv, sub_eq_add_neg])
  · simp only [sub_self, zero_add]; exact sum_const' (b m)

/-- Anti-diagonal (c = -1 - r, i.e. column n - 1 - r). -/
theorem antidiag_sum (h2 : IsUnit (2 : ZMod n)) (a b : ZMod n → ℕ) (m : ZMod n) :
    ∑ r, fold a b m r (-1 - r) = n * a (-1 - m) + ∑ x, b x := by
  unfold fold
  rw [Finset.sum_add_distrib]
  congr 1
  · have : ∀ r : ZMod n, r + (-1 - r) - m = -1 - m := fun r => by ring
    simp only [this]; exact sum_const' (a (-1 - m))
  · exact Fintype.sum_equiv (doubleEquiv h2 (1 + m)) _ _ (fun r => by
      simp only [doubleEquiv, Equiv.ofBijective_apply]; congr 1; ring)

/-- All rows, columns and both main diagonals have the same sum, when each sequence's middle term is its
average (n * b m = sum of b, and n * a (-1 - m) = sum of a). -/
theorem magic (hn : Odd n) (a b : ZMod n → ℕ) (m : ZMod n)
    (hb : n * b m = ∑ x, b x) (ha : n * a (-1 - m) = ∑ x, a x) :
    (∀ r, ∑ c, fold a b m r c = ∑ x, a x + ∑ x, b x) ∧
    (∀ c, ∑ r, fold a b m r c = ∑ x, a x + ∑ x, b x) ∧
    (∑ r, fold a b m r r = ∑ x, a x + ∑ x, b x) ∧
    (∑ r, fold a b m r (-1 - r) = ∑ x, a x + ∑ x, b x) := by
  have h2 := two_isUnit hn
  refine ⟨row_sum a b m, col_sum a b m, ?_, ?_⟩
  · rw [diag_sum h2, hb]
  · rw [antidiag_sum h2, ha]

omit [NeZero n] in
/-- Different cells use different (mula, guna) index pairs. -/
theorem cells_distinct (h2 : IsUnit (2 : ZMod n)) (m r c r' c' : ZMod n)
    (h : (r + c - m, r - c + m) = (r' + c' - m, r' - c' + m)) : r = r' ∧ c = c' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h3⟩ := h
  have hs : (2 : ZMod n) * r = 2 * r' := by linear_combination h1 + h3
  have hr : r = r' := h2.mul_left_cancel hs
  subst hr
  refine ⟨rfl, ?_⟩
  have hd : (2 : ZMod n) * c = 2 * c' := by linear_combination h1 - h3
  exact h2.mul_left_cancel hd

end GanitaPramana.Folding

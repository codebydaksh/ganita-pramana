/-
Module 3, termination, part 2: halting, for every n that is not a sum of two squares.
Author: codebydaksh

A step is (k, m, k'), stored as (k, (m, k')). Following Bauval (arXiv:1406.6809), with |k|:
  * `IsStep n s`: k, m, k' > 0, k^2 < n, m^2 - n = e k k' (e = +1 or -1), and 4 k'^2 + k^2 <= 4 n.
    By `best_iff` (part 1) the last condition says exactly that m is Bhaskara's best choice mod k.
  * `Succ n s t`: t is a step, t starts where s ends (t.k = s.k'), and s.k' divides s.m + t.m.
  * `Reduced n s`: also 4 k^2 + k'^2 <= 4 n (the step can be run backwards).
  * `Tie n s`: 4 k^2 + k'^2 = 4 n (two equally good choices when running backwards).

Proved here:
  * `reduced_succ`: the successor of a reduced step is reduced (from Theorem 3, part 1).
  * `pred_unique`: away from a tie, a step has at most one reduced predecessor.
  * `repeat_halts`: in a run with no ties, if a step repeats, the run has already reached k = 1.
  * `halts_no_tie`: so any run of Bhaskara's rule that meets no tie reaches k = 1 within
    (box n).card + 1 = 2 n^3 + 1 steps (finitely many possible steps; pigeonhole).
  * `tie_sum_two_squares`: a tie forces n = a^2 + b^2.
  * `halts_not_sum_two_squares`: hence the method halts for every n that is not a sum of two squares
    (for example every n = 3 mod 4), whichever best m is chosen at each step.
Compiled 2026-12-07 (Lean 4.35.0); imports narrowed afterwards.
Not yet: n that are sums of two squares (ties possible; Bauval, Proposition 3), and the link from this
abstract run to the signed (a, b, k) computation in Chakravala.lean. Added 2026-12-07.
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import GanitaPramana.ChakravalaHalting

namespace GanitaPramana.ChakravalaHalting2
open GanitaPramana.ChakravalaHalting

/-- A step (k, m, k'), stored as (k, (m, k')). -/
abbrev Stp := ℤ × ℤ × ℤ

def IsStep (n : ℤ) (s : Stp) : Prop :=
  0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.1 ^ 2 < n ∧
  (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ s.2.1 ^ 2 - n = e * s.1 * s.2.2) ∧
  4 * s.2.2 ^ 2 + s.1 ^ 2 ≤ 4 * n

def Reduced (n : ℤ) (s : Stp) : Prop := IsStep n s ∧ 4 * s.1 ^ 2 + s.2.2 ^ 2 ≤ 4 * n

def Succ (n : ℤ) (s t : Stp) : Prop := IsStep n t ∧ t.1 = s.2.2 ∧ s.2.2 ∣ s.2.1 + t.2.1

def Tie (n : ℤ) (s : Stp) : Prop := 4 * s.1 ^ 2 + s.2.2 ^ 2 = 4 * n

theorem abs_step {n k k' m e : ℤ} (hk : 0 < k) (hk' : 0 < k') (he : e = 1 ∨ e = -1)
    (h : m ^ 2 - n = e * k * k') : |m ^ 2 - n| = k * k' := by
  rw [h]
  rcases he with rfl | rfl <;> simp [abs_of_pos (mul_pos hk hk')]

theorem reduced_succ (n : ℤ) {s t : Stp} (hs : Reduced n s) (h : Succ n s t) : Reduced n t := by
  obtain ⟨⟨hk, hm, hk', hkn, ⟨e, he, hse⟩, h1⟩, _⟩ := hs
  obtain ⟨ht, htk, ⟨l, hl⟩⟩ := h
  refine ⟨ht, ?_⟩
  obtain ⟨_, hm2, hk2', _, ⟨e', he', hte⟩, h2⟩ := ht
  rw [htk] at hte h2 ⊢
  exact successor_reduced n s.1 s.2.2 t.2.2 s.2.1 t.2.1 l e e' hk hk' hk2' hm hm2 hkn he he'
    hse hte hl h1 h2

/-- Strict version of Proposition 1: away from equality, m is the only best choice. -/
theorem strict_best (n k k' m e : ℤ) (hk : 0 < k) (hk' : 0 < k') (hm : 0 < m)
    (he : e = 1 ∨ e = -1) (h : m ^ 2 - n = e * k * k') (h2 : 4 * k' ^ 2 + k ^ 2 < 4 * n)
    (x : ℤ) (hx : 0 < x) (hdiv : k ∣ x - m) (hne : x ≠ m) : |m ^ 2 - n| < |x ^ 2 - n| := by
  have h3 := c3_of_c2 n k k' m e hk hk' hm he h h2.le
  have hkk : 0 < k * k' := mul_pos hk hk'
  rw [abs_step hk hk' he h]
  obtain ⟨t, ht⟩ := hdiv
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hne
    linarith
  rcases he with rfl | rfl
  · have h3s : 2 * k' + 1 * k < 2 * m := by
      rcases h3.lt_or_eq with h3 | h3
      · exact h3
      · exfalso
        have hsq : (2 * k' + 1 * k) * (2 * k' + 1 * k) = (2 * m) * (2 * m) := by rw [h3]
        nlinarith [hsq, h, h2]
    rcases (show 1 ≤ t ∨ t ≤ -1 by omega) with ht1 | ht1
    · have hxm : m + k ≤ x := by nlinarith [mul_le_mul_of_nonneg_left ht1 hk.le]
      have := mul_self_lt_mul_self hm.le (by linarith : m < x)
      exact lt_abs.mpr (Or.inl (by nlinarith))
    · have hxm : x ≤ m - k := by nlinarith [mul_le_mul_of_nonneg_left ht1 hk.le]
      have := mul_self_le_mul_self hx.le hxm
      have h3k := mul_lt_mul_of_pos_left h3s hk
      exact lt_abs.mpr (Or.inr (by nlinarith))
  · have h3s : 2 * k' + -1 * k < 2 * m := by
      rcases h3.lt_or_eq with h3 | h3
      · exact h3
      · exfalso
        have hsq : (2 * k' + -1 * k) * (2 * k' + -1 * k) = (2 * m) * (2 * m) := by rw [h3]
        nlinarith [hsq, h, h2]
    rcases (show 1 ≤ t ∨ t ≤ -1 by omega) with ht1 | ht1
    · have hxm : m + k ≤ x := by nlinarith [mul_le_mul_of_nonneg_left ht1 hk.le]
      have := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ m + k) hxm
      have h3k := mul_lt_mul_of_pos_left h3s hk
      exact lt_abs.mpr (Or.inl (by nlinarith))
    · have hxm : x ≤ m - k := by nlinarith [mul_le_mul_of_nonneg_left ht1 hk.le]
      have := mul_self_lt_mul_self hx.le (by linarith : x < m)
      exact lt_abs.mpr (Or.inr (by nlinarith))

/-- Away from a tie, a step has at most one reduced predecessor. -/
theorem pred_unique (n : ℤ) {s1 s2 t : Stp} (h1 : Reduced n s1) (h2 : Reduced n s2)
    (hs1 : Succ n s1 t) (hs2 : Succ n s2 t) (hnt : ¬ Tie n s1) : s1 = s2 := by
  obtain ⟨⟨hk1, hm1, hK1, _, ⟨e1, he1, hq1⟩, _⟩, hr1⟩ := h1
  obtain ⟨⟨hk2, hm2, hK2, _, ⟨e2, he2, hq2⟩, _⟩, hr2⟩ := h2
  obtain ⟨_, ht1, hd1⟩ := hs1
  obtain ⟨_, ht2, hd2⟩ := hs2
  have hK : s1.2.2 = s2.2.2 := ht1.symm.trans ht2
  have hd2' : s1.2.2 ∣ s2.2.1 + t.2.1 := by rw [hK]; exact hd2
  have hdiv : s1.2.2 ∣ s2.2.1 - s1.2.1 := by
    have := dvd_sub hd2' hd1
    rwa [show s2.2.1 + t.2.1 - (s1.2.1 + t.2.1) = s2.2.1 - s1.2.1 by ring] at this
  have hm : s1.2.1 = s2.2.1 := by
    by_contra hne
    have hstrict : 4 * s1.1 ^ 2 + s1.2.2 ^ 2 < 4 * n := lt_of_le_of_ne hr1 hnt
    have hlt := strict_best n s1.2.2 s1.1 s1.2.1 e1 hK1 hk1 hm1 he1 (by linear_combination hq1)
      hstrict s2.2.1 hm2 hdiv (Ne.symm hne)
    have hb := best_of_c2 n s2.2.2 s2.1 s2.2.1 e2 hK2 hk2 hm2 he2 (by linear_combination hq2) hr2
    have hdiv' : s2.2.2 ∣ s1.2.1 - s2.2.1 := by
      have := dvd_neg.mpr hdiv
      rw [neg_sub, hK] at this
      exact this
    have hle := hb.2 s1.2.1 hm1 hdiv'
    linarith
  have hkk : s1.1 * s1.2.2 = s2.1 * s2.2.2 := by
    rw [← abs_step hk1 hK1 he1 hq1, ← abs_step hk2 hK2 he2 hq2, hm]
  rw [← hK] at hkk
  have hk : s1.1 = s2.1 := mul_right_cancel₀ hK1.ne' hkk
  exact Prod.ext hk (Prod.ext hm hK)

/-- In a run with no ties, a repeated step means the run has already reached k = 1. -/
theorem repeat_halts (n : ℤ) (S : ℕ → Stp) (hred : ∀ t, Reduced n (S t))
    (hsucc : ∀ t, Succ n (S t) (S (t + 1))) (hnt : ∀ t, ¬ Tie n (S t)) (h0 : (S 0).1 = 1) :
    ∀ i j, i < j → S i = S j → ∃ t < j, (S t).2.2 = 1 := by
  intro i
  induction i with
  | zero =>
    intro j hj heq
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨j', by omega, ?_⟩
    have := (hsucc j').2.1
    rw [← this, ← heq, h0]
  | succ i ih =>
    intro j hj heq
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hs2 : Succ n (S j') (S (i + 1)) := by rw [heq]; exact hsucc j'
    have hij := pred_unique n (hred i) (hred j') (hsucc i) hs2 (hnt i)
    obtain ⟨t, ht, ht1⟩ := ih j' (by omega) hij
    exact ⟨t, by omega, ht1⟩

/-- All steps lie in this finite box: 1 <= k, k' <= n and 1 <= m <= 2n. -/
def box (n : ℤ) : Finset Stp := Finset.Icc 1 n ×ˢ (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc 1 n)

theorem step_in_box (n : ℤ) (s : Stp) (hs : IsStep n s) : s ∈ box n := by
  obtain ⟨hk, hm, hk', hkn, ⟨e, he, hq⟩, h1⟩ := hs
  have habs := abs_step hk hk' he hq
  have hle : s.2.1 ^ 2 ≤ n + s.1 * s.2.2 := by
    have := le_abs_self (s.2.1 ^ 2 - n)
    linarith
  have hk1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ s.1 by omega) hk.le
  have hm1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ s.2.1 by omega) hm.le
  have hk'1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ s.2.2 by omega) hk'.le
  unfold box
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩⟩⟩
  nlinarith [sq_nonneg (s.1 - s.2.2)]

/-- Any run of Bhaskara's rule that meets no tie reaches k = 1 within (box n).card + 1 steps. -/
theorem halts_no_tie (n : ℤ) (S : ℕ → Stp) (h0red : Reduced n (S 0)) (h0 : (S 0).1 = 1)
    (hsucc : ∀ t, Succ n (S t) (S (t + 1))) (hnt : ∀ t, ¬ Tie n (S t)) :
    ∃ t < (box n).card + 1, (S t).2.2 = 1 := by
  have hred : ∀ t, Reduced n (S t) := by
    intro t
    induction t with
    | zero => exact h0red
    | succ t ih => exact reduced_succ n ih (hsucc t)
  have hmaps : ∀ t ∈ Finset.range ((box n).card + 1), S t ∈ box n :=
    fun t _ => step_in_box n (S t) (hred t).1
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases hne.lt_or_gt with h | h
  · obtain ⟨t, ht, ht1⟩ := repeat_halts n S hred hsucc hnt h0 i j h heq
    exact ⟨t, by omega, ht1⟩
  · obtain ⟨t, ht, ht1⟩ := repeat_halts n S hred hsucc hnt h0 j i h heq.symm
    exact ⟨t, by omega, ht1⟩

/-- A tie forces n to be a sum of two squares. -/
theorem tie_sum_two_squares (n : ℤ) (s : Stp) (h : Tie n s) : ∃ a b : ℤ, n = a ^ 2 + b ^ 2 := by
  unfold Tie at h
  rcases Int.even_or_odd s.2.2 with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨s.1, q, ?_⟩
    rw [hq] at h
    have h4 : 4 * (n - (s.1 ^ 2 + q ^ 2)) = 0 := by linear_combination -h
    have := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    linarith
  · exfalso
    rw [hq] at h
    have h4 : 4 * (n - s.1 ^ 2 - q ^ 2 - q) = 1 := by linear_combination -h
    have h41 : (4 : ℤ) ∣ 1 := ⟨_, h4.symm⟩
    norm_num at h41

/-- The chakravala halts for every n that is not a sum of two squares, whichever best m is chosen. -/
theorem halts_not_sum_two_squares (n : ℤ) (hn : ∀ a b : ℤ, n ≠ a ^ 2 + b ^ 2) (S : ℕ → Stp)
    (h0red : Reduced n (S 0)) (h0 : (S 0).1 = 1) (hsucc : ∀ t, Succ n (S t) (S (t + 1))) :
    ∃ t < (box n).card + 1, (S t).2.2 = 1 :=
  halts_no_tie n S h0red h0 hsucc fun t ht => by
    obtain ⟨a, b, hab⟩ := tie_sum_two_squares n (S t) ht
    exact hn a b hab

end GanitaPramana.ChakravalaHalting2

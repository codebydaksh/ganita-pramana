/-
Module 9, general theorem for Narayana's cow problem (Ganitakaumudi 13.22).
Author: codebydaksh

Proved here for EVERY number of years n (not just n < 40):
  * `S_rec`: S(m) = sum over k of C(m - 2k, k) obeys S(m+3) = S(m+2) + S(m).
  * `S_eq_cows`: so S is the cow sequence 1, 1, 1, 2, 3, 4, 6, 9, ...
  * `binom_eq`: the multiplicative binomial in Narayana.lean equals Mathlib's Nat.choose.
  * `cowsRule_general`: Narayana's verbal rule (repeated sums) gives cows (n + 2) for every n,
    i.e. it agrees with the recurrence a(n) = a(n-1) + a(n-3) for all n.
Uses Mathlib. Added 2026-12-07; subsequently compiled successfully.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import GanitaPramana.Narayana

namespace GanitaPramana.CowsGeneral
open Finset

/-- The cow sequence: one cow; each calf bears from its third year. -/
def cows : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => cows (n + 2) + cows n

def S (m : ℕ) : ℕ := ∑ k ∈ range (m + 1), Nat.choose (m - 2 * k) k

theorem pascal_trunc (m k : ℕ) :
    Nat.choose (m + 1 - 2 * k) (k + 1) = Nat.choose (m - 2 * k) (k + 1) + Nat.choose (m - 2 * k) k := by
  rcases Nat.lt_or_ge m (2 * k) with h | h
  · have h1 : m + 1 - 2 * k = 0 := by omega
    have h2 : m - 2 * k = 0 := by omega
    have hk : 0 < k := by omega
    simp [h1, h2, Nat.choose_eq_zero_of_lt hk]
  · have h1 : m + 1 - 2 * k = (m - 2 * k) + 1 := by omega
    rw [h1, Nat.choose_succ_succ']
    ring

theorem sum_ext (m d : ℕ) : ∑ k ∈ range (m + 1 + d), Nat.choose (m - 2 * k) k = S m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show ∑ k ∈ range (m + 1 + d + 1), Nat.choose (m - 2 * k) k = S m
    rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (by omega), add_zero]

theorem S_rec (m : ℕ) : S (m + 3) = S (m + 2) + S m := by
  have hA : S (m + 3) = (∑ k ∈ range (m + 3), Nat.choose (m + 1 - 2 * k) (k + 1)) + 1 := by
    show ∑ k ∈ range (m + 3 + 1), Nat.choose (m + 3 - 2 * k) k = _
    rw [sum_range_succ']
    congr 1
    · exact sum_congr rfl (fun k _ => by congr 1; omega)
  have hB : S (m + 2) = (∑ k ∈ range (m + 2), Nat.choose (m - 2 * k) (k + 1)) + 1 := by
    show ∑ k ∈ range (m + 2 + 1), Nat.choose (m + 2 - 2 * k) k = _
    rw [sum_range_succ']
    congr 1
    · exact sum_congr rfl (fun k _ => by congr 1; omega)
  have hC : ∑ k ∈ range (m + 3), Nat.choose (m - 2 * k) (k + 1)
      = ∑ k ∈ range (m + 2), Nat.choose (m - 2 * k) (k + 1) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), add_zero]
  have hD : ∑ k ∈ range (m + 3), Nat.choose (m - 2 * k) k = S m := sum_ext m 2
  have hE : ∑ k ∈ range (m + 3), Nat.choose (m + 1 - 2 * k) (k + 1)
      = ∑ k ∈ range (m + 3), (Nat.choose (m - 2 * k) (k + 1) + Nat.choose (m - 2 * k) k) :=
    sum_congr rfl (fun k _ => pascal_trunc m k)
  rw [hA, hB, ← hC, ← hD, hE, sum_add_distrib]
  ring

theorem S_eq_cows : ∀ m, S m = cows m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    rw [S_rec, S_eq_cows (n + 2), S_eq_cows n]
    simp [cows]

/-- The binomial computed in Narayana.lean (by the multiplicative formula) is the true binomial. -/
theorem binom_eq (n k : ℕ) : GanitaPramana.Narayana.binom n k = n.choose k := by
  induction k with
  | zero => simp [GanitaPramana.Narayana.binom]
  | succ k ih =>
    unfold GanitaPramana.Narayana.binom at *
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem foldl_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).foldl (· + ·) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, sum_range_succ]
    simp

/-- Narayana's term for the j-th repeated sum. -/
def g (n j : ℕ) : ℕ := if 3 * (j + 1) < n then Nat.choose (n - 3 * (j + 1) + (j + 1)) (j + 1 + 1) else 0

theorem cowsRule_eq (n : ℕ) : GanitaPramana.Narayana.cowsRule n 3 = 1 + n + ∑ j ∈ range n, g n j := by
  unfold GanitaPramana.Narayana.cowsRule
  rw [foldl_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [binom_eq, g]

theorem rule_eq_S (n : ℕ) : 1 + n + ∑ j ∈ range n, g n j = S (n + 2) := by
  show _ = ∑ k ∈ range (n + 1 + 1 + 1), Nat.choose (n + 2 - 2 * k) k
  rw [sum_range_succ', sum_range_succ', sum_range_succ,
    Nat.choose_eq_zero_of_lt (by omega : n + 2 - 2 * (n + 1 + 1) < n + 1 + 1), add_zero]
  have hs : ∑ j ∈ range n, g n j = ∑ i ∈ range n, Nat.choose (n + 2 - 2 * (i + 1 + 1)) (i + 1 + 1) := by
    apply sum_congr rfl
    intro j _
    unfold g
    split_ifs with h
    · congr 1; omega
    · symm; apply Nat.choose_eq_zero_of_lt; omega
  rw [hs]
  have e1 : Nat.choose (n + 2 - 2 * (0 + 1)) (0 + 1) = n := by simp
  have e0 : Nat.choose (n + 2 - 2 * 0) 0 = 1 := by simp
  rw [e1, e0]
  ring

/-- Narayana's rule agrees with the recurrence for every number of years. -/
theorem cowsRule_general (n : ℕ) : GanitaPramana.Narayana.cowsRule n 3 = cows (n + 2) := by
  rw [cowsRule_eq, rule_eq_S, S_eq_cows]

theorem cows_rec (n : ℕ) : cows (n + 3) = cows (n + 2) + cows n := by simp [cows]

end GanitaPramana.CowsGeneral

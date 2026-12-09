/-
Track A, step T1: the integer continued fraction of sqrt n, and its norm identity.
Author: codebydaksh

Everything is in integers; no real numbers and no square roots appear. r is any integer with
r^2 < n < (r+1)^2 (so n is not a square and r = floor(sqrt n)).

A state at stage j holds
  P = P_j, Q0 = Q_{j-1}, Q = Q_j, p1 = p_{j-1}, q1 = q_{j-1}, p2 = p_{j-2}, q2 = q_{j-2}, s = (-1)^j
starting from P_0 = 0, Q_{-1} = n, Q_0 = 1, p_{-1} = 1, q_{-1} = 0, p_{-2} = 0, q_{-2} = 1.
One step with partial quotient a:
  P_{j+1} = a Q_j - P_j
  Q_{j+1} = Q_{j-1} + a (P_j - P_{j+1})        (division-free form of (n - P_{j+1}^2) / Q_j)
  p_j = a p_{j-1} + p_{j-2},  q_j = a q_{j-1} + q_{j-2}.
The continued fraction of sqrt n uses a_j = floor((r + P_j) / Q_j).

Results:
* `inv_cf`: for every j, P_j^2 + Q_{j-1} Q_j = n, together with the three cross identities and
  p_{j-1} q_{j-2} - p_{j-2} q_{j-1} = (-1)^j. These hold for ANY choice of partial quotients.
* `norm_identity`: p_j^2 - n q_j^2 = (-1)^(j+1) Q_{j+1}.
* `det_identity`: p_j q_{j-1} - p_{j-1} q_j = (-1)^(j+1).
* `Q_succ_eq_div`: Q_{j+1} = (n - P_{j+1}^2) / Q_j exactly (the classical recurrence).
* `red_cf`: for j >= 1, 0 < Q_j, P_j <= r, r - P_j < Q_j <= r + P_j (the state is "reduced");
  hence `P_pos`: 0 < P_j and `a_pos`: a_j >= 1 for j >= 1.
Checked numerically before writing: all invariants hold for every non-square n <= 5000, j < 200.
Added 2026-12-08. Compiled with Lean 4.35.0 / Mathlib v4.35.0 on 2026-12-08; audit: propext,
Classical.choice, Quot.sound only (divmod: propext only).
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GanitaPramana.PellCF

/-- A state of the continued-fraction run at stage j (see the header for the meaning of each field). -/
structure St where
  P : ℤ
  Q0 : ℤ
  Q : ℤ
  p1 : ℤ
  q1 : ℤ
  p2 : ℤ
  q2 : ℤ
  s : ℤ

/-- One step with partial quotient `a`. -/
def step (a : ℤ) (x : St) : St :=
  ⟨a * x.Q - x.P, x.Q, x.Q0 + a * (x.P - (a * x.Q - x.P)),
   a * x.p1 + x.p2, a * x.q1 + x.q2, x.p1, x.q1, -x.s⟩

/-- Stage 0. -/
def init (n : ℤ) : St := ⟨0, n, 1, 1, 0, 0, 1, 1⟩

/-- The continued fraction of sqrt n, with a_j = floor((r + P_j) / Q_j). -/
def cf (n r : ℤ) : ℕ → St
  | 0 => init n
  | j + 1 => step ((r + (cf n r j).P) / (cf n r j).Q) (cf n r j)

/-- The algebraic invariant. It does not depend on how the partial quotients are chosen. -/
def Inv (n : ℤ) (x : St) : Prop :=
  x.P ^ 2 + x.Q0 * x.Q = n ∧
  x.p1 ^ 2 - n * x.q1 ^ 2 = x.s * x.Q ∧
  x.p1 * x.p2 - n * x.q1 * x.q2 = -x.s * x.P ∧
  x.p2 ^ 2 - n * x.q2 ^ 2 = -x.s * x.Q0 ∧
  x.p1 * x.q2 - x.p2 * x.q1 = x.s

theorem inv_init (n : ℤ) : Inv n (init n) := by
  simp only [Inv, init]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem inv_step {n : ℤ} (a : ℤ) {x : St} (h : Inv n x) : Inv n (step a x) := by
  unfold Inv at h
  obtain ⟨hA, hB, hC, hD, hE⟩ := h
  simp only [Inv, step]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hA
  · linear_combination a ^ 2 * hB + 2 * a * hC + hD
  · linear_combination a * hB + hC
  · linear_combination hB
  · linear_combination (-1 : ℤ) * hE

theorem inv_cf (n r : ℤ) : ∀ j : ℕ, Inv n (cf n r j)
  | 0 => by simp only [cf]; exact inv_init n
  | j + 1 => by simp only [cf]; exact inv_step _ (inv_cf n r j)

theorem s_cf (n r : ℤ) : ∀ j : ℕ, (cf n r j).s = (-1) ^ j
  | 0 => by simp [cf, init]
  | j + 1 => by
      simp only [cf, step]
      rw [s_cf n r j]
      ring

theorem Q0_succ (n r : ℤ) (j : ℕ) : (cf n r (j + 1)).Q0 = (cf n r j).Q := by
  simp only [cf, step]

/-- The norm identity: p_j^2 - n q_j^2 = (-1)^(j+1) Q_{j+1}.
Here p_j = (cf n r (j+1)).p1, q_j = (cf n r (j+1)).q1, Q_{j+1} = (cf n r (j+1)).Q. -/
theorem norm_identity (n r : ℤ) (j : ℕ) :
    (cf n r (j + 1)).p1 ^ 2 - n * (cf n r (j + 1)).q1 ^ 2 = (-1) ^ (j + 1) * (cf n r (j + 1)).Q := by
  have h := inv_cf n r (j + 1)
  unfold Inv at h
  obtain ⟨-, hB, -, -, -⟩ := h
  rw [s_cf] at hB
  exact hB

/-- p_j q_{j-1} - p_{j-1} q_j = (-1)^(j+1). -/
theorem det_identity (n r : ℤ) (j : ℕ) :
    (cf n r (j + 1)).p1 * (cf n r (j + 1)).q2 - (cf n r (j + 1)).p2 * (cf n r (j + 1)).q1
      = (-1) ^ (j + 1) := by
  have h := inv_cf n r (j + 1)
  unfold Inv at h
  obtain ⟨-, -, -, -, hE⟩ := h
  rw [s_cf] at hE
  exact hE

/-- Q_j Q_{j+1} = n - P_{j+1}^2, so Q_j divides n - P_{j+1}^2 exactly. -/
theorem Q_mul (n r : ℤ) (j : ℕ) :
    (cf n r j).Q * (cf n r (j + 1)).Q = n - (cf n r (j + 1)).P ^ 2 := by
  have h := inv_cf n r (j + 1)
  unfold Inv at h
  obtain ⟨hA, -⟩ := h
  rw [Q0_succ] at hA
  linarith

/-- The classical recurrence Q_{j+1} = (n - P_{j+1}^2) / Q_j, with exact division. -/
theorem Q_succ_eq_div (n r : ℤ) (j : ℕ) (h : (cf n r j).Q ≠ 0) :
    (cf n r (j + 1)).Q = (n - (cf n r (j + 1)).P ^ 2) / (cf n r j).Q := by
  rw [← Q_mul n r j, Int.mul_ediv_cancel_left _ h]

/-- b * (a / b) + a % b = a (the name in Lean 4.35.0 is `Int.mul_ediv_add_emod`). -/
theorem divmod (A B : ℤ) : B * (A / B) + A % B = A := Int.mul_ediv_add_emod A B

/-- Reduced state: 0 < Q, P <= r, r - P < Q <= r + P. -/
def Red (r : ℤ) (x : St) : Prop :=
  0 < x.Q ∧ x.P ≤ r ∧ r - x.P < x.Q ∧ x.Q ≤ r + x.P

/-- The core inequality step, in plain integers. `a` and `t` are the quotient and remainder of
(r + P) by Q. -/
theorem red_core (n r P Q Q0 a t : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2)
    (hA : P ^ 2 + Q0 * Q = n) (hQ : 0 < Q) (hP : P ≤ r) (_hl : r - P < Q) (hu : Q ≤ r + P)
    (hd : Q * a + t = r + P) (ht0 : 0 ≤ t) (ht1 : t < Q) :
    0 < Q0 + a * (P - (a * Q - P)) ∧ a * Q - P ≤ r ∧
      r - (a * Q - P) < Q0 + a * (P - (a * Q - P)) ∧
      Q0 + a * (P - (a * Q - P)) ≤ r + (a * Q - P) := by
  obtain ⟨P', hP'⟩ : ∃ P', P' = a * Q - P := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = Q0 + a * (P - P') := ⟨_, rfl⟩
  rw [← hP', ← hQ']
  have ha : 1 ≤ a := by
    by_contra h
    have h' : a ≤ 0 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' hQ.le]
  have hPt : P' = r - t := by rw [hP']; linear_combination hd
  have hprod : Q * Q' = n - P' ^ 2 := by rw [hQ', hP']; linear_combination hA
  have hP'le : P' ≤ r := by linarith
  have hP'gt : -r < P' := by linarith
  have hsq : P' ^ 2 < n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP'le) (show (0 : ℤ) ≤ r + P' by linarith)]
  have hQ'pos : 0 < Q' := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp h) hQ.le]
  have hQa : Q ≤ Q * a := by nlinarith [mul_le_mul_of_nonneg_left ha hQ.le]
  have hQle : Q ≤ r + P' := by linarith
  have g3 : r - P' < Q' := by
    by_contra h
    have e1 := mul_le_mul_of_nonneg_left (not_lt.mp h) hQ.le
    have e2 := mul_le_mul_of_nonneg_left hQle (sub_nonneg.mpr hP'le)
    nlinarith [e1, e2]
  have g4 : Q' ≤ r + P' := by
    by_contra h
    have h' : r + P' + 1 ≤ Q' := by omega
    have hQge : r - P' + 1 ≤ Q := by omega
    have e1 := mul_le_mul_of_nonneg_left h' hQ.le
    have e2 := mul_le_mul_of_nonneg_right hQge (show (0 : ℤ) ≤ r + P' + 1 by linarith)
    nlinarith [e1, e2]
  exact ⟨hQ'pos, hP'le, g3, g4⟩

theorem red_one (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) : Red r (cf n r 1) := by
  show Red r (step ((r + (init n).P) / (init n).Q) (init n))
  simp only [Red, step, init, add_zero, Int.ediv_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem red_succ (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (j : ℕ)
    (hred : Red r (cf n r j)) : Red r (cf n r (j + 1)) := by
  unfold Red at hred
  obtain ⟨hQ, hP, hl, hu⟩ := hred
  have h := inv_cf n r j
  unfold Inv at h
  obtain ⟨hA, -⟩ := h
  have hd := divmod (r + (cf n r j).P) (cf n r j).Q
  have ht0 := Int.emod_nonneg (r + (cf n r j).P) hQ.ne'
  have ht1 := Int.emod_lt_of_pos (r + (cf n r j).P) hQ
  show Red r (step ((r + (cf n r j).P) / (cf n r j).Q) (cf n r j))
  exact red_core n r _ _ _ _ _ hr1 hr2 hA hQ hP hl hu hd ht0 ht1

/-- For every j >= 1 the state is reduced. -/
theorem red_cf (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∀ j : ℕ, Red r (cf n r (j + 1))
  | 0 => red_one n r hr1 hr2
  | j + 1 => red_succ n r hr1 hr2 (j + 1) (red_cf n r hr1 hr2 j)

/-- 0 < P_j for j >= 1. -/
theorem P_pos (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (j : ℕ) :
    0 < (cf n r (j + 1)).P := by
  have h := red_cf n r hr1 hr2 j
  unfold Red at h
  obtain ⟨-, -, hl, hu⟩ := h
  linarith

/-- a_j >= 1 for j >= 1. -/
theorem a_pos (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (j : ℕ) :
    1 ≤ (r + (cf n r (j + 1)).P) / (cf n r (j + 1)).Q := by
  have h := red_cf n r hr1 hr2 j
  unfold Red at h
  obtain ⟨hQ, -, -, hu⟩ := h
  have hd := divmod (r + (cf n r (j + 1)).P) (cf n r (j + 1)).Q
  have ht1 := Int.emod_lt_of_pos (r + (cf n r (j + 1)).P) hQ
  by_contra hc
  have h' : (r + (cf n r (j + 1)).P) / (cf n r (j + 1)).Q ≤ 0 := by omega
  nlinarith [mul_le_mul_of_nonneg_left h' hQ.le]

end GanitaPramana.PellCF

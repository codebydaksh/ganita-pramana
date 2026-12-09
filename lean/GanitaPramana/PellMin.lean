/-
Track A, step T3: chakravala returns the LEAST solution of x^2 - n y^2 = 1.
Author: codebydaksh

Everything is in integers; no real numbers, no square roots, no Mathlib continued fractions.

Stage i of the continued fraction (PellCF.lean) gives two vectors u_i = (p1, q1) and w_i = (p2, q2) with
determinant +-1. Any (x, y) is uniquely alpha u_i + beta w_i, and (PellCF.Inv)
  x^2 - n y^2 = s_i (Q_i alpha^2 - 2 P_i alpha beta - Q_{i-1} beta^2),   s_i = (-1)^i.
`descent`: if alpha >= 1, beta >= 0 and x^2 - n y^2 = +-1, then (x, y) is a stage vector u_j. Proof by induction on
beta. With a = a_i and gamma = alpha - a beta, (x, y) = beta u_{i+1} + gamma w_{i+1}, and the form at stage i+1
must be +-1. Three of the four cases are impossible or immediate, by integer inequalities only:
  * gamma < 0: the form value is > 1 (`concave_gt`, a concavity identity);
  * gamma > beta: the form value is < -1 (`gamma_gt`, uses Q_{i+1} < 2 P_{i+1} + Q_i);
  * gamma = beta: forces beta = 1 and a_{i+1} = 1, so (x, y) = u_{i+1} + u_i = u_{i+2} (`gamma_eq`);
  * 0 <= gamma < beta: induction at stage i+1 with smaller beta.
At beta = 0 the form is Q_i alpha^2 = 1, so alpha = 1 and (x, y) = u_i.
`chakravala_least`: combined with T2 (`chakravala_first_cf`), the program's (a, b) solves the equation with b > 0,
and every solution (x, y) with y > 0 has y >= b.
Checked numerically before writing: every solution with n < 400, x < 3000 (345 solutions) follows exactly these
cases (gamma < 0 and gamma > beta never occur; gamma = beta only with beta = 1, a_{i+1} = 1); the concavity
identity holds as a polynomial identity.
Added 2026-12-08. Compiled with Lean 4.35.0 / Mathlib v4.35.0 on 2026-12-08 (first build); audit: propext,
Classical.choice, Quot.sound only.
-/
import GanitaPramana.ChakravalaCF

namespace GanitaPramana.PellMin
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCF

/-! ### Small integer facts -/

theorem one_of_sq (z : ℤ) (hz : 1 ≤ z) (h : z ^ 2 = 1) : z = 1 := by
  have : z ≤ 1 := by nlinarith
  omega

theorem sq_ne (G : ℤ) (h : 1 < G ∨ G < -1) (hG : G ^ 2 = 1) : False := by
  rcases h with h | h <;> nlinarith

theorem sq_form (N s G : ℤ) (h1 : N = s * G) (hs : s ^ 2 = 1) (hN : N ^ 2 = 1) : G ^ 2 = 1 := by
  rw [h1, mul_pow, hs, one_mul] at hN
  exact hN

/-! ### The quadratic form of a stage -/

/-- (alpha p1 + beta p2)^2 - n (alpha q1 + beta q2)^2 = s (Q alpha^2 - 2 P alpha beta - Q0 beta^2). -/
theorem norm_form (n : ℤ) (x : PellCF.St) (hI : PellCF.Inv n x) (α β : ℤ) :
    (α * x.p1 + β * x.p2) ^ 2 - n * (α * x.q1 + β * x.q2) ^ 2 =
      x.s * (x.Q * α ^ 2 - 2 * x.P * α * β - x.Q0 * β ^ 2) := by
  unfold PellCF.Inv at hI
  obtain ⟨-, hB, hC, hD, -⟩ := hI
  linear_combination α ^ 2 * hB + 2 * α * β * hC + β ^ 2 * hD

theorem s_sq (n r : ℤ) (i : ℕ) : (PellCF.cf n r i).s ^ 2 = 1 := by
  rw [PellCF.s_cf]
  exact pm_sq (sgn_cases i)

/-! ### Stage facts -/

theorem r_ge_one (n r : ℤ) (_hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) : 1 ≤ r := by
  have hr0 : 0 ≤ r := by nlinarith
  nlinarith

theorem Q0_pos (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∀ i : ℕ, 0 < (PellCF.cf n r i).Q0
  | 0 => by show (0 : ℤ) < n; linarith
  | i + 1 => by rw [PellCF.Q0_succ]; exact Q_pos n r hr1 hr2 i

theorem a_ge_one (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∀ i : ℕ, 1 ≤ (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q
  | 0 => by
    show (1 : ℤ) ≤ (r + 0) / 1
    rw [add_zero, Int.ediv_one]
    exact r_ge_one n r hn hr1 hr2
  | i + 1 => PellCF.a_pos n r hr1 hr2 i

/-- q_{i-1} never decreases with i. -/
theorem q1_mono (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) :
    ∀ k : ℕ, (PellCF.cf n r i).q1 ≤ (PellCF.cf n r (i + k)).q1
  | 0 => le_rfl
  | k + 1 => by
    have ih := q1_mono n r hn hr1 hr2 i k
    have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn hr1 hr2]
    obtain ⟨-, -, hq1, -, hq2⟩ := cf_nonneg n r hr1 hr2 hr0 (i + k)
    have ha := a_ge_one n r hn hr1 hr2 (i + k)
    have hm := mul_le_mul_of_nonneg_right ha hq1
    show (PellCF.cf n r i).q1 ≤ (r + (PellCF.cf n r (i + k)).P) / (PellCF.cf n r (i + k)).Q *
      (PellCF.cf n r (i + k)).q1 + (PellCF.cf n r (i + k)).q2
    linarith

/-! ### The four cases of the descent -/

/-- gamma < 0: the form at the next stage is > 1. -/
theorem concave_gt (a β γ Q P Q0 P' Q' : ℤ) (_ha : 1 ≤ a) (hβ : 1 ≤ β) (hγ : γ < 0)
    (hα : 1 ≤ a * β + γ) (hQ : 1 ≤ Q) (hQ0 : 1 ≤ Q0) (hQ' : 1 ≤ Q')
    (hP'def : P' = a * Q - P) (hQ'def : Q' = Q0 + a * (P - P')) :
    1 < Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2 := by
  have key : a * β * (Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2) =
      (a * β + γ) * (Q' * β ^ 2) + (-γ) * (Q0 * β ^ 2) + a * β * Q * (-γ) * (a * β + γ) := by
    rw [hQ'def, hP'def]; ring
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  have h1 : 1 ≤ Q' * β ^ 2 := by nlinarith
  have h2 : 1 ≤ Q0 * β ^ 2 := by nlinarith
  have t1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ a * β + γ by linarith)
  have t2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ -γ by linarith)
  have hab : 0 < a * β := by nlinarith
  have t3 : 0 < a * β * Q * (-γ) * (a * β + γ) :=
    mul_pos (mul_pos (mul_pos hab (by linarith)) (by linarith)) (by linarith)
  by_contra hcon
  push Not at hcon
  have t4 := mul_le_mul_of_nonneg_left hcon hab.le
  linarith

/-- gamma > beta: the form at the next stage is < -1. -/
theorem gamma_gt (β γ Q P' Q' : ℤ) (hβ : 1 ≤ β) (hγ : β < γ) (hQ : 1 ≤ Q) (hP' : 1 ≤ P')
    (hk : Q' < 2 * P' + Q) : Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2 < -1 := by
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  have h1 : 0 ≤ 2 * P' * β * (γ - β) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 1 ≤ Q * ((γ - β) * (γ + β)) := by
    have e1 : 1 ≤ (γ - β) * (γ + β) := by nlinarith
    nlinarith
  have h3 : β ^ 2 * 1 ≤ β ^ 2 * (2 * P' + Q - Q') :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
  linarith

/-- gamma = beta: the form value +-1 forces beta = 1 and Q' = 2 P' + Q - 1. -/
theorem gamma_eq (β Q P' Q' : ℤ) (hβ : 1 ≤ β) (hk : Q' < 2 * P' + Q)
    (hG : (Q' * β ^ 2 - 2 * P' * β * β - Q * β ^ 2) ^ 2 = 1) : β = 1 ∧ Q' = 2 * P' + Q - 1 := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2 * P' + Q - Q' := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have e : Q' * β ^ 2 - 2 * P' * β * β - Q * β ^ 2 = -(β ^ 2 * k) := by rw [hkdef]; ring
  rw [e, neg_sq] at hG
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hk1 (sq_nonneg β)
  have hz : 1 ≤ β ^ 2 * k := by linarith
  have hz1 := one_of_sq _ hz hG
  have hbb : β ^ 2 ≤ 1 := by linarith
  have hb1' : β ≤ 1 := by nlinarith
  have hb1 : β = 1 := by omega
  refine ⟨hb1, ?_⟩
  rw [hb1, one_pow, one_mul] at hz1
  omega

/-- beta = 0: the form is Q alpha^2 = +-1, so alpha = 1. -/
theorem base_one (α Q P Q0 : ℤ) (hα : 1 ≤ α) (hQ : 0 < Q)
    (h : (Q * α ^ 2 - 2 * P * α * 0 - Q0 * 0 ^ 2) ^ 2 = 1) : α = 1 := by
  have e : Q * α ^ 2 - 2 * P * α * 0 - Q0 * 0 ^ 2 = Q * α ^ 2 := by ring
  rw [e] at h
  have ha2 : 1 ≤ α ^ 2 := by nlinarith
  have hz : 1 ≤ Q * α ^ 2 := by nlinarith
  have hz1 := one_of_sq _ hz h
  have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ Q by omega) (sq_nonneg α)
  have hle : α ^ 2 ≤ 1 := by linarith
  have : α ≤ 1 := by nlinarith
  omega

/-! ### The descent -/

/-- Every vector alpha u_i + beta w_i with alpha >= 1, beta >= 0 and norm +-1 is a stage vector u_j. -/
theorem descent (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∀ B : ℕ, ∀ (i : ℕ) (α β : ℤ), 1 ≤ α → 0 ≤ β → β < (B : ℤ) →
      ((α * (PellCF.cf n r i).p1 + β * (PellCF.cf n r i).p2) ^ 2 -
        n * (α * (PellCF.cf n r i).q1 + β * (PellCF.cf n r i).q2) ^ 2) ^ 2 = 1 →
      ∃ j : ℕ, α * (PellCF.cf n r i).p1 + β * (PellCF.cf n r i).p2 = (PellCF.cf n r j).p1 ∧
        α * (PellCF.cf n r i).q1 + β * (PellCF.cf n r i).q2 = (PellCF.cf n r j).q1 := by
  intro B
  induction B with
  | zero =>
    intro i α β _ hβ hβB _
    exact absurd hβB (by omega)
  | succ B ih =>
    intro i α β hα hβ hβB hN
    have hQi := Q_pos n r hr1 hr2 i
    rcases (show β = 0 ∨ 1 ≤ β by omega) with hβ0 | hβ1
    · -- beta = 0
      rw [hβ0] at hN
      have hG := sq_form _ _ _ (norm_form n (PellCF.cf n r i) (PellCF.inv_cf n r i) α 0) (s_sq n r i) hN
      have hα1 := base_one α (PellCF.cf n r i).Q (PellCF.cf n r i).P (PellCF.cf n r i).Q0 hα hQi hG
      refine ⟨i, ?_, ?_⟩
      · rw [hα1, hβ0]; ring
      · rw [hα1, hβ0]; ring
    · obtain ⟨a, ha⟩ : ∃ a, a = (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q := ⟨_, rfl⟩
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = α - a * β := ⟨_, rfl⟩
      have hvx : α * (PellCF.cf n r i).p1 + β * (PellCF.cf n r i).p2 =
          β * (PellCF.cf n r (i + 1)).p1 + γ * (PellCF.cf n r (i + 1)).p2 := by
        show _ = β * ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).p1 +
          (PellCF.cf n r i).p2) + γ * (PellCF.cf n r i).p1
        rw [← ha, hγ]; ring
      have hvy : α * (PellCF.cf n r i).q1 + β * (PellCF.cf n r i).q2 =
          β * (PellCF.cf n r (i + 1)).q1 + γ * (PellCF.cf n r (i + 1)).q2 := by
        show _ = β * ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).q1 +
          (PellCF.cf n r i).q2) + γ * (PellCF.cf n r i).q1
        rw [← ha, hγ]; ring
      have hN' : ((β * (PellCF.cf n r (i + 1)).p1 + γ * (PellCF.cf n r (i + 1)).p2) ^ 2 -
          n * (β * (PellCF.cf n r (i + 1)).q1 + γ * (PellCF.cf n r (i + 1)).q2) ^ 2) ^ 2 = 1 := by
        rw [← hvx, ← hvy]; exact hN
      have hG := sq_form _ _ _
        (norm_form n (PellCF.cf n r (i + 1)) (PellCF.inv_cf n r (i + 1)) β γ) (s_sq n r (i + 1)) hN'
      rw [PellCF.Q0_succ] at hG
      -- facts about stages i and i+1
      have hQ0 := Q0_pos n r hn hr1 hr2 i
      have ha1 : 1 ≤ a := by rw [ha]; exact a_ge_one n r hn hr1 hr2 i
      have hP' := PellCF.P_pos n r hr1 hr2 i
      have hred := PellCF.red_cf n r hr1 hr2 i
      unfold PellCF.Red at hred
      obtain ⟨hQ', -, -, hQ'u⟩ := hred
      have hP3 : r < (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q :=
        P_next_lt r (PellCF.cf n r i).P (PellCF.cf n r i).Q hQi
      have hk : (PellCF.cf n r (i + 1)).Q < 2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q := by
        linarith
      have hPdef : (PellCF.cf n r (i + 1)).P = a * (PellCF.cf n r i).Q - (PellCF.cf n r i).P := by
        subst ha; rfl
      have hQdef : (PellCF.cf n r (i + 1)).Q =
          (PellCF.cf n r i).Q0 + a * ((PellCF.cf n r i).P - (PellCF.cf n r (i + 1)).P) := by
        subst ha; rfl
      rcases (show γ < 0 ∨ (0 ≤ γ ∧ γ < β) ∨ γ = β ∨ β < γ by omega) with h | h | h | h
      · -- gamma < 0: impossible
        exfalso
        exact sq_ne _ (Or.inl (concave_gt a β γ (PellCF.cf n r i).Q (PellCF.cf n r i).P
          (PellCF.cf n r i).Q0 (PellCF.cf n r (i + 1)).P (PellCF.cf n r (i + 1)).Q ha1 hβ1 h
          (by linarith) (by omega) (by omega) (by omega) hPdef hQdef)) hG
      · -- 0 <= gamma < beta: descend to stage i+1
        obtain ⟨hg0, hgb⟩ := h
        obtain ⟨j, hj1, hj2⟩ := ih (i + 1) β γ hβ1 hg0 (by omega) hN'
        exact ⟨j, by rw [hvx]; exact hj1, by rw [hvy]; exact hj2⟩
      · -- gamma = beta: the vector is u_{i+2}
        rw [h] at hG
        obtain ⟨hb1, hkq⟩ := gamma_eq β (PellCF.cf n r i).Q (PellCF.cf n r (i + 1)).P
          (PellCF.cf n r (i + 1)).Q hβ1 hk hG
        have hq1 : (r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q = 1 :=
          quot_one _ _ hQ' hQ'u (by linarith)
        have hcf2 : PellCF.cf n r (i + 2) = PellCF.step 1 (PellCF.cf n r (i + 1)) := by
          show PellCF.step ((r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q)
            (PellCF.cf n r (i + 1)) = _
          rw [hq1]
        refine ⟨i + 2, ?_, ?_⟩
        · rw [hvx, h, hb1, hcf2]
          show 1 * (PellCF.cf n r (i + 1)).p1 + 1 * (PellCF.cf n r (i + 1)).p2 =
            1 * (PellCF.cf n r (i + 1)).p1 + (PellCF.cf n r (i + 1)).p2
          ring
        · rw [hvy, h, hb1, hcf2]
          show 1 * (PellCF.cf n r (i + 1)).q1 + 1 * (PellCF.cf n r (i + 1)).q2 =
            1 * (PellCF.cf n r (i + 1)).q1 + (PellCF.cf n r (i + 1)).q2
          ring
      · -- gamma > beta: impossible
        exfalso
        exact sq_ne _ (Or.inr (gamma_gt β γ (PellCF.cf n r i).Q (PellCF.cf n r (i + 1)).P
          (PellCF.cf n r (i + 1)).Q hβ1 h (by omega) (by omega) hk)) hG

/-! ### Minimality -/

/-- Track A. For every non-square n > 1 (r = floor sqrt n), the program `chakravala` stops with k = 1 and returns
(a, b) with a^2 - n b^2 = 1 and b > 0, and every solution (x, y) of x^2 - n y^2 = 1 with y > 0 has b <= y:
the returned solution is the least one. -/
theorem chakravala_least (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∃ fuel, (chakravala n fuel (startState n)).k = 1 ∧
      (chakravala n fuel (startState n)).a ^ 2 - n * (chakravala n fuel (startState n)).b ^ 2 = 1 ∧
      0 < (chakravala n fuel (startState n)).b ∧
      ∀ x y : ℤ, 0 < y → x ^ 2 - n * y ^ 2 = 1 → (chakravala n fuel (startState n)).b ≤ y := by
  obtain ⟨fuel, i, hi1, hout, hnorm, hfirst⟩ := chakravala_first_cf n r hn hsq hr1 hr2
  -- the norm of stage j is (-1)^j Q_j
  have hnj : ∀ j : ℕ, (PellCF.cf n r j).p1 ^ 2 - n * (PellCF.cf n r j).q1 ^ 2 =
      (-1) ^ j * (PellCF.cf n r j).Q := by
    intro j
    have h := PellCF.inv_cf n r j
    unfold PellCF.Inv at h
    obtain ⟨-, hB, -, -, -⟩ := h
    rw [hB, PellCF.s_cf]
  refine ⟨fuel, (congrArg State.k hout).trans rfl, ?_, ?_, ?_⟩
  · rw [hout]
    show (PellCF.cf n r i).p1 ^ 2 - n * (PellCF.cf n r i).q1 ^ 2 = 1
    rw [hnj i]; exact hnorm
  · rw [hout]
    show 0 < (PellCF.cf n r i).q1
    have hm := q1_mono n r hn hr1 hr2 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega] at hm
    have h1 : (PellCF.cf n r 1).q1 = 1 := by
      show (r + 0) / 1 * 0 + 1 = 1
      simp
    linarith
  · intro x y hy hxy
    rw [hout]
    show (PellCF.cf n r i).q1 ≤ y
    rcases (show |x| = 0 ∨ 1 ≤ |x| by have := abs_nonneg x; omega) with h0 | hx1
    · exfalso
      rw [abs_eq_zero.mp h0] at hxy
      nlinarith [mul_pos (show (0 : ℤ) < n by linarith) (pow_pos hy 2)]
    · have e : (|x| * 1 + y * 0) ^ 2 - n * (|x| * 0 + y * 1) ^ 2 = x ^ 2 - n * y ^ 2 := by
        rw [← sq_abs x]; ring
      have hN : ((|x| * (PellCF.cf n r 0).p1 + y * (PellCF.cf n r 0).p2) ^ 2 -
          n * (|x| * (PellCF.cf n r 0).q1 + y * (PellCF.cf n r 0).q2) ^ 2) ^ 2 = 1 := by
        show ((|x| * 1 + y * 0) ^ 2 - n * (|x| * 0 + y * 1) ^ 2) ^ 2 = 1
        rw [e, hxy, one_pow]
      obtain ⟨j, hjp, hjq⟩ := descent n r hn hr1 hr2 (y.toNat + 1) 0 |x| y hx1 hy.le (by omega) hN
      have hxj : |x| = (PellCF.cf n r j).p1 := by
        rw [← hjp]; show |x| = |x| * 1 + y * 0; ring
      have hyj : y = (PellCF.cf n r j).q1 := by
        rw [← hjq]; show y = |x| * 0 + y * 1; ring
      have hj1 : 1 ≤ j := by
        rcases (show j = 0 ∨ 1 ≤ j by omega) with h | h
        · exfalso
          rw [h] at hyj
          have : y = 0 := hyj
          omega
        · exact h
      have hnormj : (-1) ^ j * (PellCF.cf n r j).Q = 1 := by
        rw [← hnj j, ← hxj, ← hyj, sq_abs]; exact hxy
      have hij : i ≤ j := by
        by_contra hc
        exact hfirst j hj1 (by omega) hnormj
      have hm := q1_mono n r hn hr1 hr2 i (j - i)
      rw [show i + (j - i) = j by omega, ← hyj] at hm
      exact hm

end GanitaPramana.PellMin

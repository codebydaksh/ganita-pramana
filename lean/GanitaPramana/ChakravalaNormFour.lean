/-
Option 1B, residual lemma R1: primitive solutions of norm +-4 are convergents (integer-only).
Author: codebydaksh

Candidate extension. Imports PellMin and changes no existing module.

`norm4_convergent`: for a non-square n >= 17 with r = floor(sqrt n), every pair of positive coprime integers (x, y)
with x^2 - n y^2 = 4 or -4 equals the convergent vector (p_{j-1}, q_{j-1}) of some stage j of `PellCF.cf`.
Proof: the descent of PellMin (Lagrange), with the four cases sharpened for |G| = 4.
  beta = 0:          coprimality forces alpha = 1.
  0 <= gamma < beta: induction on beta, as before.
  gamma < 0:         the concavity identity gives G >= beta^2 + Q delta alpha (delta = -gamma), so G = 4, beta = 1,
                     Q delta <= 3, and n = (P' - Q delta)^2 + 4 Q <= 16 (`concave4`).
  gamma > beta:      G <= -6 (`gamma_gt4`).
  gamma = beta:      coprimality forces beta = 1, then Q' = 2 P' + Q - 4; a next partial quotient >= 2 would give
                     2 P' + Q <= 7 and n <= 16 (`small_n`), so it is 1 and the vector is u_{i+2}.
The hypothesis n >= 17 is used only to exclude the last two small-n configurations; it is not optimised.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.PellMin

set_option maxHeartbeats 1000000

namespace GanitaPramana.ChakravalaNormFour
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCF GanitaPramana.PellMin

/-! ### Arithmetic lemmas -/

theorem unit_one (α x y : ℤ) (hα : 1 ≤ α) (hx : α ∣ x) (hy : α ∣ y) (hxy : IsCoprime x y) : α = 1 := by
  rcases Int.isUnit_iff.mp (hxy.isUnit_of_dvd' hx hy) with h | h
  · exact h
  · omega

theorem sq_form4 (N s G : ℤ) (h1 : N = s * G) (hs : s ^ 2 = 1) (hN : N ^ 2 = 16) : G ^ 2 = 16 := by
  rw [h1, mul_pow, hs, one_mul] at hN
  exact hN

theorem neg_four (z : ℤ) (hz : z ≤ -1) (h : z ^ 2 = 16) : z = -4 := by
  have h1 : -4 ≤ z := by nlinarith
  have h2 : z ≤ -4 := by nlinarith
  linarith

/-- gamma < 0 with |G| = 4 forces n <= 16. -/
theorem concave4 (a β γ Q P Q0 P' Q' n : ℤ) (ha : 1 ≤ a) (hβ : 1 ≤ β) (hγ : γ < 0)
    (hα : 1 ≤ a * β + γ) (hQ : 1 ≤ Q) (hQ0 : 1 ≤ Q0) (hQ' : 1 ≤ Q') (hP' : 1 ≤ P')
    (hP'def : P' = a * Q - P) (hQ'def : Q' = Q0 + a * (P - P')) (hn : P' ^ 2 + Q * Q' = n)
    (hG : (Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2) ^ 2 = 16) : n ≤ 16 := by
  have key : a * β * (Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2) =
      (a * β + γ) * (Q' * β ^ 2) + (-γ) * (Q0 * β ^ 2) + a * β * Q * (-γ) * (a * β + γ) := by
    rw [hQ'def, hP'def]; ring
  generalize hGd : Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2 = G at key hG
  have hγ1 : γ ≤ -1 := by omega
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  have h1 : (a * β + γ) * β ^ 2 ≤ (a * β + γ) * (Q' * β ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h2 : (-γ) * β ^ 2 ≤ (-γ) * (Q0 * β ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hab : 0 < a * β := by nlinarith
  have hQd : 1 ≤ Q * (-γ) := by nlinarith
  have hX : 1 ≤ Q * (-γ) * (a * β + γ) := by nlinarith
  have hlow : β ^ 2 + Q * (-γ) * (a * β + γ) ≤ G := by
    by_contra hc
    have hc' := mul_lt_mul_of_pos_left (not_le.mp hc) hab
    linarith
  have hG2 : 2 ≤ G := by linarith
  have hG4a : G ≤ 4 := by nlinarith
  have hG4b : 4 ≤ G := by nlinarith
  have hG4 : G = 4 := by linarith
  rw [hG4] at hlow hGd
  have hβle : β ≤ 1 := by nlinarith
  have hβ1 : β = 1 := by omega
  subst hβ1
  have hQd3 : Q * (-γ) ≤ 3 := by nlinarith
  have hQ3 : Q ≤ 3 := by nlinarith
  have hQ'val : Q' = 4 + 2 * P' * γ + Q * γ ^ 2 := by linarith
  rw [hQ'val] at hn hQ'
  have hQg2 : 1 ≤ Q * γ ^ 2 := by nlinarith
  have hup : P' + Q * γ ≤ 1 := by
    by_contra hc
    have hc' : Q * (-γ) + 2 ≤ P' := by linarith [not_le.mp hc]
    have hm := mul_le_mul_of_nonneg_left hc' (show (0 : ℤ) ≤ -γ by linarith)
    nlinarith
  have ht2 : 0 ≤ P' + Q * γ + 2 := by linarith
  have ht := mul_nonneg ht2 (show (0 : ℤ) ≤ 1 - (P' + Q * γ) by linarith)
  nlinarith

/-- gamma > beta: the form at the next stage is <= -6. -/
theorem gamma_gt4 (β γ Q P' Q' : ℤ) (hβ : 1 ≤ β) (hγ : β < γ) (hQ : 1 ≤ Q) (hP' : 1 ≤ P')
    (hk : Q' < 2 * P' + Q) : Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2 ≤ -6 := by
  have e : Q' * β ^ 2 - 2 * P' * β * γ - Q * γ ^ 2 =
      -(β ^ 2 * (2 * P' + Q - Q')) - 2 * (P' * β * (γ - β)) - Q * ((γ - β) * (γ + β)) := by ring
  have hgb : 1 ≤ γ - β := by omega
  have hPb : 1 ≤ P' * β := by nlinarith
  have h1 : 1 ≤ P' * β * (γ - β) := by nlinarith
  have e1 : 3 ≤ (γ - β) * (γ + β) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ γ - β - 1 by omega) (show (0 : ℤ) ≤ γ + β - 3 by omega)]
  have h2 : 3 ≤ Q * ((γ - β) * (γ + β)) := by nlinarith
  have h3 : β ^ 2 * 1 ≤ β ^ 2 * (2 * P' + Q - Q') :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  rw [e]
  linarith

/-- The gamma = beta configuration with a next partial quotient >= 2 forces n <= 16. -/
theorem small_n (P' Q n : ℤ) (hP' : 1 ≤ P') (hQ : 1 ≤ Q) (hs : 2 * P' + Q ≤ 7)
    (hn : n = P' ^ 2 + Q * (2 * P' + Q - 4)) : n ≤ 16 := by
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ 7 - 2 * P' - Q by linarith) (show (0 : ℤ) ≤ 3 + Q by linarith),
    mul_nonneg (show (0 : ℤ) ≤ P' - 1 by linarith) (show (0 : ℤ) ≤ 5 - P' by linarith)]

/-! ### The descent for norm +-4 -/

theorem descent4 (n r : ℤ) (hn : 16 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (x y : ℤ)
    (hxy : IsCoprime x y) (hN : (x ^ 2 - n * y ^ 2) ^ 2 = 16) :
    ∀ B : ℕ, ∀ (i : ℕ) (α β : ℤ), 1 ≤ α → 0 ≤ β → β < (B : ℤ) →
      x = α * (PellCF.cf n r i).p1 + β * (PellCF.cf n r i).p2 →
      y = α * (PellCF.cf n r i).q1 + β * (PellCF.cf n r i).q2 →
      ∃ j : ℕ, x = (PellCF.cf n r j).p1 ∧ y = (PellCF.cf n r j).q1 := by
  have hn1 : 1 < n := by linarith
  intro B
  induction B with
  | zero =>
    intro i α β _ hβ hβB _ _
    exact absurd hβB (by omega)
  | succ B ih =>
    intro i α β hα hβ hβB hx hy
    have hQi := Q_pos n r hr1 hr2 i
    rcases (show β = 0 ∨ 1 ≤ β by omega) with hβ0 | hβ1
    · -- beta = 0: coprimality gives alpha = 1
      subst hβ0
      have hα1 : α = 1 := unit_one α x y hα ⟨(PellCF.cf n r i).p1, by rw [hx]; ring⟩
        ⟨(PellCF.cf n r i).q1, by rw [hy]; ring⟩ hxy
      refine ⟨i, ?_, ?_⟩
      · rw [hx, hα1]; ring
      · rw [hy, hα1]; ring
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
      have hx' := hx.trans hvx
      have hy' := hy.trans hvy
      have hform := norm_form n (PellCF.cf n r (i + 1)) (PellCF.inv_cf n r (i + 1)) β γ
      rw [← hx', ← hy'] at hform
      have hG := sq_form4 _ _ _ hform (s_sq n r (i + 1)) hN
      rw [PellCF.Q0_succ] at hG
      -- facts about stages i and i+1
      have hQ0 := Q0_pos n r hn1 hr1 hr2 i
      have ha1 : 1 ≤ a := by rw [ha]; exact a_ge_one n r hn1 hr1 hr2 i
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
      have hnPQ : (PellCF.cf n r (i + 1)).P ^ 2 + (PellCF.cf n r i).Q * (PellCF.cf n r (i + 1)).Q = n := by
        have hI := PellCF.inv_cf n r (i + 1)
        unfold PellCF.Inv at hI
        obtain ⟨hPQ, -, -, -, -⟩ := hI
        rw [PellCF.Q0_succ] at hPQ
        exact hPQ
      rcases (show γ < 0 ∨ (0 ≤ γ ∧ γ < β) ∨ γ = β ∨ β < γ by omega) with h | h | h | h
      · -- gamma < 0: impossible for n >= 17
        exfalso
        have := concave4 a β γ (PellCF.cf n r i).Q (PellCF.cf n r i).P (PellCF.cf n r i).Q0
          (PellCF.cf n r (i + 1)).P (PellCF.cf n r (i + 1)).Q n ha1 hβ1 h (by linarith) (by omega)
          (by omega) (by omega) (by omega) hPdef hQdef hnPQ hG
        linarith
      · -- 0 <= gamma < beta: descend to stage i+1
        obtain ⟨hg0, hgb⟩ := h
        exact ih (i + 1) β γ hβ1 hg0 (by omega) hx' hy'
      · -- gamma = beta: coprimality gives beta = 1, and the vector is u_{i+2}
        rw [h] at hG hx' hy'
        have hb1 : β = 1 := unit_one β x y hβ1
          ⟨(PellCF.cf n r (i + 1)).p1 + (PellCF.cf n r (i + 1)).p2, by rw [hx']; ring⟩
          ⟨(PellCF.cf n r (i + 1)).q1 + (PellCF.cf n r (i + 1)).q2, by rw [hy']; ring⟩ hxy
        rw [hb1] at hG hx' hy'
        have e : (PellCF.cf n r (i + 1)).Q * 1 ^ 2 - 2 * (PellCF.cf n r (i + 1)).P * 1 * 1 -
            (PellCF.cf n r i).Q * 1 ^ 2 =
            (PellCF.cf n r (i + 1)).Q - 2 * (PellCF.cf n r (i + 1)).P - (PellCF.cf n r i).Q := by ring
        rw [e] at hG
        have hz := neg_four _ (by linarith) hG
        have hq1 : (r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q = 1 := by
          refine quot_one _ _ hQ' hQ'u ?_
          by_contra hc
          have hc' := not_lt.mp hc
          have hQv : (PellCF.cf n r (i + 1)).Q =
              2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q - 4 := by linarith
          have hn' : n = (PellCF.cf n r (i + 1)).P ^ 2 + (PellCF.cf n r i).Q *
              (2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q - 4) := by
            rw [← hQv]; exact hnPQ.symm
          have := small_n (PellCF.cf n r (i + 1)).P (PellCF.cf n r i).Q n (by omega) (by omega)
            (by linarith) hn'
          linarith
        have hcf2 : PellCF.cf n r (i + 2) = PellCF.step 1 (PellCF.cf n r (i + 1)) := by
          show PellCF.step ((r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q)
            (PellCF.cf n r (i + 1)) = _
          rw [hq1]
        refine ⟨i + 2, ?_, ?_⟩
        · rw [hx', hcf2]
          show 1 * (PellCF.cf n r (i + 1)).p1 + 1 * (PellCF.cf n r (i + 1)).p2 =
            1 * (PellCF.cf n r (i + 1)).p1 + (PellCF.cf n r (i + 1)).p2
          ring
        · rw [hy', hcf2]
          show 1 * (PellCF.cf n r (i + 1)).q1 + 1 * (PellCF.cf n r (i + 1)).q2 =
            1 * (PellCF.cf n r (i + 1)).q1 + (PellCF.cf n r (i + 1)).q2
          ring
      · -- gamma > beta: impossible
        exfalso
        have := gamma_gt4 β γ (PellCF.cf n r i).Q (PellCF.cf n r (i + 1)).P (PellCF.cf n r (i + 1)).Q
          hβ1 h (by omega) (by omega) hk
        nlinarith

/-- R1. For n >= 17, every positive coprime solution of x^2 - n y^2 = +-4 is a convergent vector. -/
theorem norm4_convergent (n r : ℤ) (hn : 16 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (x y : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hN : x ^ 2 - n * y ^ 2 = 4 ∨ x ^ 2 - n * y ^ 2 = -4) :
    ∃ j : ℕ, x = (PellCF.cf n r j).p1 ∧ y = (PellCF.cf n r j).q1 := by
  have hN2 : (x ^ 2 - n * y ^ 2) ^ 2 = 16 := by
    rcases hN with h | h <;> rw [h] <;> norm_num
  exact descent4 n r hn hr1 hr2 x y hxy hN2 (y.toNat + 1) 0 x y (by linarith) hy.le (by omega)
    (by show x = x * 1 + y * 0; ring) (by show y = x * 0 + y * 1; ring)

end GanitaPramana.ChakravalaNormFour

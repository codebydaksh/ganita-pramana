/-
Module 3, termination, part 6: halting for every non-square n, ties included.
Author: codebydaksh

Part 2 proved halting when no tie can occur (n not a sum of two squares). Here ties are allowed.
Notation as in part 2: a step s = (k, m, k'), its reverse rev s = (k', m, k).

Facts proved:
  * `succ_rev`: if t follows s, then rev s follows rev t (every step can be run backwards).
  * `pair_facts`: two different reduced steps with the same successor form a "tie pair"
    (k, m1, k'), (k, m2, k') with 4k^2 + k'^2 = 4n, m1 + m2 = 2k, m1^2 - n = -(m2^2 - n), 2 <= k' <= k.
    Their reverses (k', m1, k), (k', m2, k) are the "twins".
  * `lemV`: every successor of a twin is in the tie pair.
  * `lemU`: a successor of a tie-pair step is either a twin, or the only successor of both pair steps.
  * `repeat_halts_gen`: hence in any run of best choices, a repeated step means the run already reached k = 1
    (by strong induction: a repeat forces an earlier repeat, or forces the first step (1, a0, k1) to be a
    twin or a pair step, impossible since its first entry is 1 while k, k' >= 2).
  * `halts_general`: any run of best choices from a reduced first step with first entry 1 reaches k = 1
    within (box n).card + 1 steps, for every n (squares excluded only by the hypotheses of the run).
The argument follows the structure Bauval (arXiv:1406.6809, Proposition 3) sketches; the details here are ours.
Checked numerically on all n <= 20000 before writing. Added 2026-12-08; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaHalting2

namespace GanitaPramana.ChakravalaHalting3
open GanitaPramana.ChakravalaHalting GanitaPramana.ChakravalaHalting2

/-- The reverse of a step: (k, m, k') becomes (k', m, k). -/
def rev (s : Stp) : Stp := (s.2.2, s.2.1, s.1)

theorem rev_rev (s : Stp) : rev (rev s) = s := rfl

theorem rev_inj {s t : Stp} (h : rev s = rev t) : s = t := by
  rw [← rev_rev s, h, rev_rev]

theorem isStep_rev (n : ℤ) {s : Stp} (hs : Reduced n s) : IsStep n (rev s) := by
  obtain ⟨⟨hk, hm, hk', _, ⟨e, he, hq⟩, h1⟩, hr⟩ := hs
  refine ⟨hk', hm, hk, ?_, ⟨e, he, ?_⟩, ?_⟩
  · show s.2.2 ^ 2 < n
    nlinarith [mul_pos hk hk]
  · show s.2.1 ^ 2 - n = e * s.2.2 * s.1
    linear_combination hq
  · show 4 * s.1 ^ 2 + s.2.2 ^ 2 ≤ 4 * n
    exact hr

/-- If t follows s, then rev s follows rev t. -/
theorem succ_rev (n : ℤ) {s t : Stp} (hs : Reduced n s) (h : Succ n s t) : Succ n (rev t) (rev s) := by
  obtain ⟨_, ht1, hd⟩ := h
  refine ⟨isStep_rev n hs, ?_, ?_⟩
  · show s.2.2 = t.1
    exact ht1.symm
  · show t.1 ∣ t.2.1 + s.2.1
    rw [ht1, add_comm]
    exact hd

theorem best_of_isStep (n : ℤ) {x : Stp} (h : IsStep n x) : Best n x.1 x.2.1 := by
  obtain ⟨hk, hm, hk', _, ⟨e, he, hq⟩, h1⟩ := h
  exact best_of_c2 n _ _ _ e hk hk' hm he hq h1

theorem abs_of_isStep (n : ℤ) {x : Stp} (h : IsStep n x) : |x.2.1 ^ 2 - n| = x.1 * x.2.2 := by
  obtain ⟨hk, _, hk', _, ⟨e, he, hq⟩, _⟩ := h
  exact abs_step hk hk' he hq

/-! ### Tie pairs and twins -/

structure Pair (n : ℤ) where
  k : ℤ
  k' : ℤ
  m1 : ℤ
  m2 : ℤ
  hk : 0 < k
  hk' : 0 < k'
  h1 : 0 < m1
  h2 : 0 < m2
  hne : m1 ≠ m2
  hsum : m1 + m2 = 2 * k
  htie : 4 * k ^ 2 + k' ^ 2 = 4 * n
  habs : |m1 ^ 2 - n| = k * k'
  hopp : m1 ^ 2 - n = -(m2 ^ 2 - n)
  hdiv : k' ∣ m2 - m1
  hk2 : 2 ≤ k'
  hkk : k' ≤ k
  hs1 : IsStep n (k, m1, k')
  hs2 : IsStep n (k, m2, k')

namespace Pair
variable {n : ℤ} (p : Pair n)

def InP (s : Stp) : Prop := s = (p.k, p.m1, p.k') ∨ s = (p.k, p.m2, p.k')
def InW (s : Stp) : Prop := s = (p.k', p.m1, p.k) ∨ s = (p.k', p.m2, p.k)

theorem rev_InP {s : Stp} (h : p.InP s) : p.InW (rev s) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rev_InW {s : Stp} (h : p.InW s) : p.InP (rev s) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem habs2 : |p.m2 ^ 2 - n| = p.k * p.k' := by
  have : p.m2 ^ 2 - n = -(p.m1 ^ 2 - n) := by linear_combination p.hopp
  rw [this, abs_neg, p.habs]

/-- A positive number whose |x^2 - n| is k k' is m1 or m2. -/
theorem sq_pick (x : ℤ) (hx : 0 < x) (h : |x ^ 2 - n| = p.k * p.k') : x = p.m1 ∨ x = p.m2 := by
  have e1 : (x ^ 2 - n) ^ 2 = (p.k * p.k') ^ 2 := by rw [← sq_abs, h]
  have e2 : (p.m1 ^ 2 - n) ^ 2 = (p.k * p.k') ^ 2 := by rw [← sq_abs, p.habs]
  have hprod : (x ^ 2 - p.m1 ^ 2) * (x ^ 2 - p.m2 ^ 2) = 0 := by
    linear_combination e1 - e2 - (x ^ 2 - p.m1 ^ 2) * p.hopp
  rcases mul_eq_zero.mp hprod with h0 | h0
  · left
    rcases mul_self_eq_mul_self_iff.mp (show x * x = p.m1 * p.m1 by nlinarith) with h3 | h3
    · exact h3
    · nlinarith [p.h1]
  · right
    rcases mul_self_eq_mul_self_iff.mp (show x * x = p.m2 * p.m2 by nlinarith) with h3 | h3
    · exact h3
    · nlinarith [p.h2]

end Pair

/-- Two different reduced steps with the same successor form a tie pair. -/
theorem pair_facts (n : ℤ) {X1 X2 T : Stp} (hr1 : Reduced n X1) (hr2 : Reduced n X2)
    (hs1 : Succ n X1 T) (hs2 : Succ n X2 T) (hne : X1 ≠ X2) :
    ∃ p : Pair n, p.InP X1 ∧ p.InP X2 := by
  have hX1 := hr1.1
  have hX2 := hr2.1
  obtain ⟨⟨hk1, hm1, hK1, _, ⟨e1, he1, hq1⟩, hl1⟩, hrr1⟩ := hr1
  obtain ⟨⟨hk2, hm2, hK2, _, ⟨e2, he2, hq2⟩, _⟩, hrr2⟩ := hr2
  obtain ⟨_, ht1, hd1⟩ := hs1
  obtain ⟨_, ht2, hd2⟩ := hs2
  have hK : X1.2.2 = X2.2.2 := ht1.symm.trans ht2
  have hd2' : X1.2.2 ∣ X2.2.1 + T.2.1 := by rw [hK]; exact hd2
  have hdiv : X1.2.2 ∣ X2.2.1 - X1.2.1 := by
    have := dvd_sub hd2' hd1
    rwa [show X2.2.1 + T.2.1 - (X1.2.1 + T.2.1) = X2.2.1 - X1.2.1 by ring] at this
  have hdiv' : X2.2.2 ∣ X1.2.1 - X2.2.1 := by
    have := dvd_neg.mpr hdiv
    rw [neg_sub, hK] at this
    exact this
  have hb1 := best_of_c2 n X1.2.2 X1.1 X1.2.1 e1 hK1 hk1 hm1 he1 (by linear_combination hq1) hrr1
  have hb2 := best_of_c2 n X2.2.2 X2.1 X2.2.1 e2 hK2 hk2 hm2 he2 (by linear_combination hq2) hrr2
  have a1 := abs_step hk1 hK1 he1 hq1
  have a2 := abs_step hk2 hK2 he2 hq2
  have habs_eq : |X1.2.1 ^ 2 - n| = |X2.2.1 ^ 2 - n| :=
    le_antisymm (hb1.2 _ hm2 hdiv) (hb2.2 _ hm1 hdiv')
  have hk_eq : X1.1 = X2.1 := by
    have h : X1.1 * X1.2.2 = X2.1 * X1.2.2 := by rw [← a1, habs_eq, a2, hK]
    exact mul_right_cancel₀ hK1.ne' h
  have hm_ne : X1.2.1 ≠ X2.2.1 := by
    intro h
    exact hne (Prod.ext hk_eq (Prod.ext h hK))
  have htie : 4 * X1.1 ^ 2 + X1.2.2 ^ 2 = 4 * n := by
    by_contra hc
    have hlt := lt_of_le_of_ne hrr1 hc
    have := strict_best n X1.2.2 X1.1 X1.2.1 e1 hK1 hk1 hm1 he1 (by linear_combination hq1) hlt
      X2.2.1 hm2 hdiv (Ne.symm hm_ne)
    linarith
  have hopp : X1.2.1 ^ 2 - n = -(X2.2.1 ^ 2 - n) := by
    rcases abs_eq_abs.mp habs_eq with h | h
    · exfalso
      apply hm_ne
      rcases mul_self_eq_mul_self_iff.mp (show X1.2.1 * X1.2.1 = X2.2.1 * X2.2.1 by nlinarith) with h3 | h3
      · exact h3
      · nlinarith
    · exact h
  have hkk : X1.2.2 ≤ X1.1 := by nlinarith
  have hK2' : 2 ≤ X1.2.2 := by
    by_contra hc
    have h1' : X1.2.2 = 1 := by omega
    rw [h1'] at htie
    have h4 : 4 * (n - X1.1 ^ 2) = 1 := by linear_combination -htie
    have h41 : (4 : ℤ) ∣ 1 := ⟨_, h4.symm⟩
    norm_num at h41
  have hsum : X1.2.1 + X2.2.1 = 2 * X1.1 := by
    have hpos : 0 < 2 * X1.1 - X1.2.2 := by linarith
    rcases he1 with rfl | rfl
    · have q1 : (2 * X1.2.1) * (2 * X1.2.1) = (2 * X1.1 + X1.2.2) * (2 * X1.1 + X1.2.2) := by
        linear_combination 4 * hq1 - htie
      have q2 : (2 * X2.2.1) * (2 * X2.2.1) = (2 * X1.1 - X1.2.2) * (2 * X1.1 - X1.2.2) := by
        linear_combination 4 * hopp - 4 * hq1 - htie
      rcases mul_self_eq_mul_self_iff.mp q1 with r1 | r1 <;>
        rcases mul_self_eq_mul_self_iff.mp q2 with r2 | r2 <;> linarith
    · have q1 : (2 * X1.2.1) * (2 * X1.2.1) = (2 * X1.1 - X1.2.2) * (2 * X1.1 - X1.2.2) := by
        linear_combination 4 * hq1 - htie
      have q2 : (2 * X2.2.1) * (2 * X2.2.1) = (2 * X1.1 + X1.2.2) * (2 * X1.1 + X1.2.2) := by
        linear_combination 4 * hopp - 4 * hq1 - htie
      rcases mul_self_eq_mul_self_iff.mp q1 with r1 | r1 <;>
        rcases mul_self_eq_mul_self_iff.mp q2 with r2 | r2 <;> linarith
  have hX2eq : X2 = (X1.1, X2.2.1, X1.2.2) := Prod.ext hk_eq.symm (Prod.ext rfl hK.symm)
  have hs2' : IsStep n (X1.1, X2.2.1, X1.2.2) := hX2eq ▸ hX2
  refine ⟨⟨X1.1, X1.2.2, X1.2.1, X2.2.1, hk1, hK1, hm1, hm2, hm_ne, hsum, htie, a1, hopp, hdiv,
    hK2', hkk, hX1, hs2'⟩, Or.inl rfl, Or.inr hX2eq⟩

/-- Every successor of a twin is in the tie pair (general form). -/
theorem lemV0 {n : ℤ} (p : Pair n) (μ μbar : ℤ) (hsum : μ + μbar = 2 * p.k)
    (hb : Best n p.k μbar) (habs' : |μbar ^ 2 - n| = p.k * p.k') {T : Stp} (hT : IsStep n T)
    (hT1 : T.1 = p.k) (hd : p.k ∣ μ + T.2.1) : p.InP T := by
  have hbT := best_of_isStep n hT
  rw [hT1] at hbT
  have hTm : 0 < T.2.1 := hT.2.1
  have d1 : p.k ∣ μbar - T.2.1 := by
    have h2k : p.k ∣ 2 * p.k := ⟨2, by ring⟩
    have := dvd_sub h2k hd
    rwa [show 2 * p.k - (μ + T.2.1) = μbar - T.2.1 by linarith] at this
  have d2 : p.k ∣ T.2.1 - μbar := by
    have := dvd_neg.mpr d1
    rwa [neg_sub] at this
  have le1 := hbT.2 μbar hb.1 d1
  have le2 := hb.2 T.2.1 hTm d2
  have heqabs : |T.2.1 ^ 2 - n| = p.k * p.k' := by rw [← habs']; exact le_antisymm le1 le2
  have aT := abs_of_isStep n hT
  rw [hT1] at aT
  have hy : T.2.2 = p.k' := by
    have h : p.k * T.2.2 = p.k * p.k' := by rw [← aT, heqabs]
    exact mul_left_cancel₀ p.hk.ne' h
  rcases p.sq_pick T.2.1 hTm heqabs with hm | hm
  · exact Or.inl (Prod.ext hT1 (Prod.ext hm hy))
  · exact Or.inr (Prod.ext hT1 (Prod.ext hm hy))

theorem lemV {n : ℤ} (p : Pair n) (X T : Stp) (hX : p.InW X) (h : Succ n X T) : p.InP T := by
  obtain ⟨hT, hT1, hd⟩ := h
  rcases hX with rfl | rfl
  · exact lemV0 p p.m1 p.m2 p.hsum (best_of_isStep n p.hs2) p.habs2 hT hT1 hd
  · exact lemV0 p p.m2 p.m1 (by linarith [p.hsum]) (best_of_isStep n p.hs1) p.habs hT hT1 hd

/-- A successor of a pair step is a twin, or the only successor of both pair steps. -/
theorem lemU {n : ℤ} (p : Pair n) (X T X' T' : Stp) (hX : p.InP X) (h : Succ n X T) (hTW : ¬ p.InW T)
    (hX' : p.InP X') (h' : Succ n X' T') : T' = T := by
  obtain ⟨hT, hT1, hd⟩ := h
  obtain ⟨hT', hT1', hd'⟩ := h'
  -- the first entries and the class of the second entries
  have hX1 : X.2.2 = p.k' := by rcases hX with rfl | rfl <;> rfl
  have hX1' : X'.2.2 = p.k' := by rcases hX' with rfl | rfl <;> rfl
  rw [hX1] at hT1 hd
  rw [hX1'] at hT1' hd'
  have hcl : p.k' ∣ X'.2.1 - X.2.1 := by
    rcases hX with rfl | rfl <;> rcases hX' with rfl | rfl
    · simp
    · exact p.hdiv
    · have := dvd_neg.mpr p.hdiv; rwa [neg_sub] at this
    · simp
  have hcls : p.k' ∣ T'.2.1 - T.2.1 := by
    have := dvd_sub (dvd_sub hd' hd) hcl
    rwa [show X'.2.1 + T'.2.1 - (X.2.1 + T.2.1) - (X'.2.1 - X.2.1) = T'.2.1 - T.2.1 by ring] at this
  have hcls' : p.k' ∣ T.2.1 - T'.2.1 := by
    have := dvd_neg.mpr hcls; rwa [neg_sub] at this
  have hbT := best_of_isStep n hT
  have hbT' := best_of_isStep n hT'
  rw [hT1] at hbT
  rw [hT1'] at hbT'
  have hν : T.2.1 = T'.2.1 := by
    by_contra hne
    obtain ⟨hk0, hm0, hy0, _, ⟨e, he, hq⟩, hl⟩ := hT
    rw [hT1] at hk0 hq hl
    rcases lt_or_eq_of_le hl with hlt | heq
    · have := strict_best n p.k' T.2.2 T.2.1 e hk0 hy0 hm0 he hq hlt T'.2.1 hbT'.1 hcls (Ne.symm hne)
      have := hbT'.2 T.2.1 hm0 hcls'
      linarith
    · apply hTW
      have hy : T.2.2 = p.k := by
        have hsq : T.2.2 * T.2.2 = p.k * p.k := by nlinarith [p.htie]
        rcases mul_self_eq_mul_self_iff.mp hsq with h3 | h3
        · exact h3
        · nlinarith [p.hk]
      have habsT : |T.2.1 ^ 2 - n| = p.k * p.k' := by
        rw [abs_step hk0 hy0 he hq, hy, mul_comm]
      rcases p.sq_pick T.2.1 hm0 habsT with hm | hm
      · exact Or.inl (Prod.ext hT1 (Prod.ext hm hy))
      · exact Or.inr (Prod.ext hT1 (Prod.ext hm hy))
  have aT := abs_of_isStep n hT
  have aT' := abs_of_isStep n hT'
  rw [hT1] at aT
  rw [hT1'] at aT'
  have hy : T'.2.2 = T.2.2 := by
    have h : p.k' * T'.2.2 = p.k' * T.2.2 := by rw [← aT', ← aT, hν]
    exact mul_left_cancel₀ p.hk'.ne' h
  exact Prod.ext (hT1'.trans hT1.symm) (Prod.ext hν.symm hy)

/-- In any run of best choices, a repeated step means the run has already reached k = 1. -/
theorem repeat_halts_gen (n : ℤ) (S : ℕ → Stp) (hred : ∀ t, Reduced n (S t))
    (hsucc : ∀ t, Succ n (S t) (S (t + 1))) (h0 : (S 0).1 = 1) :
    ∀ j i, i < j → S i = S j → ∃ t < j, (S t).2.2 = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij heq
  by_contra hno
  push Not at hno
  have hfirst : ∀ t, (S (t + 1)).1 = (S t).2.2 := fun t => (hsucc t).2.1
  rcases i with _ | i'
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    apply hno j' (by omega)
    rw [← hfirst j', ← heq, h0]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    by_cases hpe : S i' = S j'
    · obtain ⟨t, ht, ht1⟩ := ih j' (by omega) i' (by omega) hpe
      exact hno t (by omega) ht1
    · have hs2 : Succ n (S j') (S (i' + 1)) := by rw [heq]; exact hsucc j'
      obtain ⟨p, hP1, hP2⟩ := pair_facts n (hred i') (hred j') (hsucc i') hs2 hpe
      have h0P : ¬ p.InP (S 0) := by
        intro h
        have := p.hk2
        have := p.hkk
        rcases h with h | h
        · have h' : (S 0).1 = p.k := congrArg Prod.fst h
          omega
        · have h' : (S 0).1 = p.k := congrArg Prod.fst h
          omega
      have h0W : ¬ p.InW (S 0) := by
        intro h
        have := p.hk2
        rcases h with h | h
        · have h' : (S 0).1 = p.k' := congrArg Prod.fst h
          omega
        · have h' : (S 0).1 = p.k' := congrArg Prod.fst h
          omega
      by_cases hW : p.InW (S (i' + 1))
      · exfalso
        have key : ∀ d, d ≤ i' + 1 → p.InP (S (i' + 1 - d)) ∨ p.InW (S (i' + 1 - d)) := by
          intro d
          induction d with
          | zero => intro _; rw [Nat.sub_zero]; exact Or.inr hW
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            have ht1 : i' + 1 - d = (i' + 1 - (d + 1)) + 1 := by omega
            rw [ht1] at hprev
            have hrs := succ_rev n (hred (i' + 1 - (d + 1))) (hsucc (i' + 1 - (d + 1)))
            rcases hprev with hp | hw
            · right
              have h1 := lemV p _ _ (p.rev_InP hp) hrs
              have h2 := p.rev_InP h1
              rwa [rev_rev] at h2
            · left
              by_cases hrw : p.InW (rev (S (i' + 1 - (d + 1))))
              · have h2 := p.rev_InW hrw
                rwa [rev_rev] at h2
              · exfalso
                have hU := lemU p _ _ _ _ (p.rev_InW hw) hrs hrw hP1 (hsucc i')
                exact hrw (hU ▸ hW)
        have h00 := key (i' + 1) le_rfl
        rw [Nat.sub_self] at h00
        rcases h00 with h | h
        · exact h0P h
        · exact h0W h
      · -- the successor of the pair is unique: trace both copies back three steps
        obtain ⟨i2, rfl⟩ : ∃ i2, i' = i2 + 1 := by
          rcases i' with _ | i2
          · exact absurd hP1 h0P
          · exact ⟨i2, rfl⟩
        have hW2 : p.InW (S i2) := by
          have hrs := succ_rev n (hred i2) (hsucc i2)
          have h2 := p.rev_InP (lemV p _ _ (p.rev_InP hP1) hrs)
          rwa [rev_rev] at h2
        obtain ⟨i3, rfl⟩ : ∃ i3, i2 = i3 + 1 := by
          rcases i2 with _ | i3
          · exact absurd hW2 h0W
          · exact ⟨i3, rfl⟩
        obtain ⟨j2, rfl⟩ : ∃ j2, j' = j2 + 1 := ⟨j' - 1, by omega⟩
        have hW2' : p.InW (S j2) := by
          have hrs := succ_rev n (hred j2) (hsucc j2)
          have h2 := p.rev_InP (lemV p _ _ (p.rev_InP hP2) hrs)
          rwa [rev_rev] at h2
        obtain ⟨j3, rfl⟩ : ∃ j3, j2 = j3 + 1 := by
          rcases j2 with _ | j3
          · exact absurd hW2' h0W
          · exact ⟨j3, rfl⟩
        have hA : rev (S i3) = S (i3 + 1 + 1 + 1) :=
          lemU p _ _ _ _ hP1 (hsucc (i3 + 1 + 1)) hW (p.rev_InW hW2) (succ_rev n (hred i3) (hsucc i3))
        have hB : rev (S j3) = S (i3 + 1 + 1 + 1) :=
          lemU p _ _ _ _ hP1 (hsucc (i3 + 1 + 1)) hW (p.rev_InW hW2') (succ_rev n (hred j3) (hsucc j3))
        have h33 : S i3 = S j3 := rev_inj (hA.trans hB.symm)
        obtain ⟨t, ht, ht1⟩ := ih j3 (by omega) i3 (by omega) h33
        exact hno t (by omega) ht1

/-- Any run of best choices from a reduced first step with first entry 1 reaches k = 1,
within (box n).card + 1 steps. Ties are allowed. -/
theorem halts_general (n : ℤ) (S : ℕ → Stp) (h0red : Reduced n (S 0)) (h0 : (S 0).1 = 1)
    (hsucc : ∀ t, Succ n (S t) (S (t + 1))) :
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
  · obtain ⟨t, ht, ht1⟩ := repeat_halts_gen n S hred hsucc h0 j i h heq
    exact ⟨t, by omega, ht1⟩
  · obtain ⟨t, ht, ht1⟩ := repeat_halts_gen n S hred hsucc h0 i j h heq.symm
    exact ⟨t, by omega, ht1⟩

end GanitaPramana.ChakravalaHalting3

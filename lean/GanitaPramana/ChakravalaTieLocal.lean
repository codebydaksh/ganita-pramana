/-
The local tie mechanism of Bhaskara's rule: two best multipliers form a two-step diamond.
Author: codebydaksh

Candidate extension. Imports ChakravalaPrefix (for `inv_step`); changes no existing module.

At a state s with |k| = K, write BestIn for "best choice" (any tie-break).
`distinct_best`: two distinct best multipliers m < m' satisfy m' = m + K, m^2 < n and (m + K)^2 - n = n - m^2.
`tie_lt` (D1): at a tie reached by an admissible run, K < K', where K' = |k| after the lower step. Time 0 has
  no tie (parity). At time t + 1, `ChakravalaHalting.successor_reduced` gives K <= K'; equality forces K = 2m and
  n = 5 m^2, excluded by `five_state` (mod 5 for m = 1, parity for m = 2).
`forced`: under the strict condition 4 K2^2 + K1^2 < 4n, `ChakravalaHalting2.strict_best` leaves exactly one best
  multiplier.
`diamond_coords`: the integer identity at the end of the diamond (no square roots): exact products only.
`diamond_state`: from the lower choice m the next best multiplier is forced to be m + K; from m + K it is forced to
  be m; both middle states have |k| = K' >= 2; the two end states have the same k and opposite (a, b).
`diamond_run`: the same, packaged for two arbitrary distinct best multipliers at time t of an admissible run.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaPrefix

namespace GanitaPramana.ChakravalaTieLocal
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaPrefix

/-! ### A. Two distinct best multipliers -/

/-- A point strictly between the two sides of a tie is strictly better than the lower one. -/
theorem between_lt (n m1 x m2 : ℤ) (hm1 : 0 < m1) (h1 : m1 < x) (h2 : x < m2)
    (hopp : m1 ^ 2 - n = -(m2 ^ 2 - n)) : |x ^ 2 - n| < |m1 ^ 2 - n| := by
  have hx1 : m1 ^ 2 < x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < x + m1 by linarith)]
  have hx2 : x ^ 2 < m2 ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h2) (show 0 < m2 + x by linarith)]
  have hneg : m1 ^ 2 - n < 0 := by linarith
  rw [abs_of_neg hneg]
  rcases le_or_gt (x ^ 2 - n) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  · rw [abs_of_pos h]
    linarith

/-- Two distinct best multipliers are m and m + |k|, on opposite sides of sqrt n, with equal values. -/
theorem distinct_best (n : ℤ) (s : State) (hv : Valid n s) (hab : IsCoprime s.a s.b) (hk : s.k ≠ 0)
    (m1 m2 : ℤ) (h1 : BestIn n s m1) (h2 : BestIn n s m2) (hlt : m1 < m2) :
    m2 = m1 + |s.k| ∧ m1 ^ 2 < n ∧ (m1 + |s.k|) ^ 2 - n = n - m1 ^ 2 := by
  obtain ⟨hp1, hd1, hb1⟩ := h1
  obtain ⟨hp2, hd2, hb2⟩ := h2
  have hbk := coprime_b_k n s hv hab
  have heq : |m1 ^ 2 - n| = |m2 ^ 2 - n| := le_antisymm (hb1 m2 hp2 hd2) (hb2 m1 hp1 hd1)
  have hsq12 : m1 ^ 2 < m2 ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hp1 hp2)]
  have hopp : m1 ^ 2 - n = -(m2 ^ 2 - n) := by
    rcases abs_eq_abs.mp heq with h | h
    · exfalso
      linarith
    · exact h
  have hm1n : m1 ^ 2 < n := by linarith
  have hK : 0 < |s.k| := abs_pos.mpr hk
  have hcl : s.k ∣ m2 - m1 := (class_iff m1 s hbk hd1 m2).mp hd2
  obtain ⟨j, hj⟩ := (abs_dvd _ _).mpr hcl
  have hj1 : 1 ≤ j := by
    by_contra hc
    have hc' : j ≤ 0 := by omega
    nlinarith [mul_nonneg hK.le (show (0 : ℤ) ≤ -j by linarith)]
  have hj2 : j = 1 := by
    by_contra hc
    have hc' : 2 ≤ j := by omega
    have hx : 0 < m1 + |s.k| := by linarith
    have hdx : s.k ∣ s.a + s.b * (m1 + |s.k|) := by
      rw [class_iff m1 s hbk hd1, add_sub_cancel_left]
      exact (dvd_abs _ _).mpr dvd_rfl
    have hle := hb1 _ hx hdx
    have hxm2 : m1 + |s.k| < m2 := by
      nlinarith [mul_nonneg hK.le (show (0 : ℤ) ≤ j - 2 by linarith)]
    have hlt' := between_lt n m1 (m1 + |s.k|) m2 hp1 (by linarith) hxm2 hopp
    linarith
  have hm2 : m2 = m1 + |s.k| := by
    rw [hj2, mul_one] at hj
    linarith
  refine ⟨hm2, hm1n, ?_⟩
  rw [← hm2]
  linarith

/-! ### B. The tie inequality K < K' (D1) -/

/-- At a tie, 2m + K = 2K'. -/
theorem tie_two (n K K' m : ℤ) (hK : 0 < K) (hp : K' * K = n - m ^ 2)
    (ht : (m + K) ^ 2 - n = n - m ^ 2) : 2 * m + K = 2 * K' :=
  mul_left_cancel₀ hK.ne' (by linear_combination ht - 2 * hp)

/-- At a tie, 4K'^2 + K^2 = 4n. -/
theorem tie_four (n K K' m : ℤ) (hp : K' * K = n - m ^ 2) (h2K : 2 * m + K = 2 * K') :
    4 * K' ^ 2 + K ^ 2 = 4 * n := by
  linear_combination 4 * hp - (2 * K' - K + 2 * m) * h2K

/-- The arithmetic of D1: K < K', or the exceptional case K = 2m, n = 5m^2. -/
theorem d1_arith (n Kp K K' mp m l e : ℤ) (hKp : 0 < Kp) (hK : 0 < K) (hK' : 0 < K') (hmp : 0 < mp)
    (hm : 0 < m) (hkn : Kp ^ 2 < n) (he : e = 1 ∨ e = -1) (hq : mp ^ 2 - n = e * Kp * K)
    (hsum : mp + m = K * l) (hc2 : 4 * K ^ 2 + Kp ^ 2 ≤ 4 * n) (hp : K' * K = n - m ^ 2)
    (ht : (m + K) ^ 2 - n = n - m ^ 2) : K < K' ∨ (K = 2 * m ∧ n = 5 * m ^ 2) := by
  have h2K := tie_two n K K' m hK hp ht
  have h4 := tie_four n K K' m hp h2K
  have hsr := ChakravalaHalting.successor_reduced n Kp K K' mp m l e (-1) hKp hK hK' hmp hm hkn he
    (Or.inr rfl) hq (by linear_combination hp) hsum hc2 (le_of_eq h4)
  have hle : K ≤ K' := by
    by_contra hc
    have hlt : K' < K := not_le.mp hc
    have hsq := sq_lt_sq' (by linarith) hlt
    linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact Or.inl h
  · right
    have hK2 : K = 2 * m := by linarith
    refine ⟨hK2, ?_⟩
    rw [← h] at hp
    linear_combination -hp + (K + 2 * m) * hK2

/-- m = 1 is impossible: c^2 - 5b^2 = +-2 has no solution mod 5. -/
theorem no_sq_mod5 (c b : ℤ) (h : c ^ 2 - 5 * b ^ 2 = 2 ∨ c ^ 2 - 5 * b ^ 2 = -2) : False := by
  obtain ⟨j, r, hjr, hr0, hr5⟩ : ∃ j r : ℤ, c = 5 * j + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨c / 5, c % 5, by omega, by omega, by omega⟩
  subst hjr
  have key : (5 * j + r) ^ 2 - 5 * b ^ 2 = 5 * (5 * j ^ 2 + 2 * j * r - b ^ 2) + r * r := by ring
  rw [key] at h
  interval_cases r <;> omega

/-- The exceptional case after cancelling: m (c^2 - 5b^2) = +-2 with the parity condition for m = 2. -/
theorem five_contra (m c b : ℤ) (hm : 0 < m)
    (h : m * (c ^ 2 - 5 * b ^ 2) = 2 ∨ m * (c ^ 2 - 5 * b ^ 2) = -2) (hpar : m = 2 → 2 ∣ c + b) :
    False := by
  have hd : m ∣ 2 := by
    rcases h with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨-(c ^ 2 - 5 * b ^ 2), by linear_combination h⟩
  have hm2 : m ≤ 2 := Int.le_of_dvd (by norm_num) hd
  interval_cases m
  · apply no_sq_mod5 c b
    rcases h with h | h
    · left
      linarith
    · right
      linarith
  · obtain ⟨p, hp⟩ := hpar rfl
    have hc : c = 2 * p - b := by linarith
    subst hc
    have key : (2 * p - b) ^ 2 - 5 * b ^ 2 = 4 * (p ^ 2 - p * b - b ^ 2) := by ring
    rw [key] at h
    omega

/-- The exceptional case K = 2m, n = 5m^2 cannot occur at a state. -/
theorem five_state (a b k n m : ℤ) (hv : a ^ 2 - n * b ^ 2 = k) (hk : k = 2 * m ∨ k = -(2 * m))
    (hn : n = 5 * m ^ 2) (hm : 0 < m) (hd : k ∣ a + b * m) : False := by
  subst hn
  have hd2 : 2 * m ∣ a + b * m := by
    rcases hk with rfl | rfl
    · exact hd
    · exact neg_dvd.mp hd
  have hma : m ∣ a := by
    have h1 : m ∣ a + b * m := dvd_trans ⟨2, by ring⟩ hd2
    have h2 := dvd_sub h1 (dvd_mul_left m b)
    rwa [add_sub_cancel_right] at h2
  obtain ⟨c, rfl⟩ := hma
  apply five_contra m c b hm
  · rcases hk with rfl | rfl
    · left
      exact mul_left_cancel₀ hm.ne' (by linear_combination hv)
    · right
      exact mul_left_cancel₀ hm.ne' (by linear_combination hv)
  · intro hm2
    subst hm2
    obtain ⟨q, hq⟩ := hd2
    exact ⟨q, by linarith⟩

/-- D1: at a tie (m and m + |k| both best) reached by an admissible run, |k| < |k'| after the lower step. -/
theorem tie_lt (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (t : ℕ) (m : ℤ) (hb1 : BestIn n (X t) m)
    (hb2 : BestIn n (X t) (m + |(X t).k|)) : |(X t).k| < |(step n m (X t)).k| := by
  obtain ⟨h0, hbest, hstep⟩ : X 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (X t) (M t)) ∧
      (∀ t, X (t + 1) = step n (M t) (X t)) := hX
  obtain ⟨hv, hab, hk, hkn⟩ := run_inv n hn hsq X M h0 hbest hstep t
  have hK : 0 < |(X t).k| := abs_pos.mpr hk
  obtain ⟨-, hmn, ht⟩ := distinct_best n (X t) hv hab hk m (m + |(X t).k|) hb1 hb2 (by linarith)
  have hbk := coprime_b_k n _ hv hab
  obtain ⟨h3, -⟩ := divides_of_coprime n _ _ _ _ hv hbk hb1.2.1
  have e3 : (step n m (X t)).k * (X t).k = m ^ 2 - n := Int.ediv_mul_cancel h3
  have hneg : m ^ 2 - n < 0 := by linarith
  have hp : |(step n m (X t)).k| * |(X t).k| = n - m ^ 2 := by
    rw [← abs_mul, e3, abs_of_neg hneg]
    ring
  have hkL : (step n m (X t)).k ≠ 0 := by
    intro h0'
    rw [h0', zero_mul] at e3
    exact hsq m (by linarith)
  have hK' : 0 < |(step n m (X t)).k| := abs_pos.mpr hkL
  rcases Nat.eq_zero_or_pos t with htz | htp
  · exfalso
    subst htz
    have hk1 : (X 0).k = 1 := by simp [h0]
    have h2 := tie_two n _ _ m hK hp ht
    rw [hk1, abs_one] at h2
    omega
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨hKp, hmp, -, hkpn, ⟨e, he, hq⟩, hc2⟩ := run_isStep n hn hsq X M h0 hbest hstep t'
    obtain ⟨hv', hab', hk', -⟩ := run_inv n hn hsq X M h0 hbest hstep t'
    have hd : (X (t' + 1)).k ∣ M t' + m := by
      have h := hb1.2.1
      rw [hstep t'] at h ⊢
      exact (class_shift n (M t') (X t') hv' hab' hk' (hbest t').2.1 m).mp h
    obtain ⟨l, hl⟩ := (abs_dvd _ _).mpr hd
    rcases d1_arith n (|(X t').k|) (|(X (t' + 1)).k|) (|(step n m (X (t' + 1))).k|) (M t') m l e hKp hK hK'
        hmp hb1.1 hkpn he hq hl hc2 hp ht with hlt | ⟨hK2, hn5⟩
    · exact hlt
    · exfalso
      exact five_state (X (t' + 1)).a (X (t' + 1)).b (X (t' + 1)).k n m hv
        ((abs_eq (by linarith [hb1.1])).mp hK2) hn5 hb1.1 hb1.2.1

/-! ### C. Forced multipliers -/

/-- Under the strict condition, the best multiplier is unique. -/
theorem forced (n : ℤ) (s : State) (hv : Valid n s) (hab : IsCoprime s.a s.b) (K1 K2 y e : ℤ)
    (hK1 : |s.k| = K1) (hK1p : 0 < K1) (hK2 : 0 < K2) (hy : 0 < y) (he : e = 1 ∨ e = -1)
    (h : y ^ 2 - n = e * K1 * K2) (hs : 4 * K2 ^ 2 + K1 ^ 2 < 4 * n)
    (hdy : s.k ∣ s.a + s.b * y) (x : ℤ) (hx : BestIn n s x) : x = y := by
  by_contra hne
  have hbk := coprime_b_k n s hv hab
  have hcl : s.k ∣ x - y := (class_iff y s hbk hdy x).mp hx.2.1
  have hcl' : K1 ∣ x - y := by
    rw [← hK1]
    exact (abs_dvd _ _).mpr hcl
  have hlt := ChakravalaHalting2.strict_best n K1 K2 y e hK1p hK2 hy he h hs x hx.1 hcl' hne
  have hle := hx.2.2 y hy hdy
  linarith

/-! ### E. The end of the diamond, in integer coordinates -/

/-- Exact products for the two two-step paths give opposite (a, b) and equal k at the end. -/
theorem diamond_coords (n a b k m K kL kU aL aU bL bU a2L a2U b2L b2U k2L k2U : ℤ)
    (hk : k ≠ 0) (hkL : kL ≠ 0)
    (eaL : aL * k = a * m + n * b) (ebL : bL * k = a + b * m)
    (eaU : aU * k = a * (m + K) + n * b) (ebU : bU * k = a + b * (m + K))
    (ht : (m + K) ^ 2 - n = n - m ^ 2) (hkU : kU = -kL)
    (ea2L : a2L * kL = aL * (m + K) + n * bL) (eb2L : b2L * kL = aL + bL * (m + K))
    (ek2L : k2L * kL = (m + K) ^ 2 - n)
    (ea2U : a2U * kU = aU * m + n * bU) (eb2U : b2U * kU = aU + bU * m)
    (ek2U : k2U * kU = m ^ 2 - n) :
    a2L = -a2U ∧ b2L = -b2U ∧ k2L = k2U := by
  have hkk : kL * k ≠ 0 := mul_ne_zero hkL hk
  have hA : (a2L + a2U) * (kL * k) = 0 := by
    linear_combination k * ea2L - k * ea2U + (m + K) * eaL + n * ebL - m * eaU - n * ebU +
      k * a2U * hkU
  have hB : (b2L + b2U) * (kL * k) = 0 := by
    linear_combination k * eb2L - k * eb2U + eaL + (m + K) * ebL - eaU - m * ebU + k * b2U * hkU
  have hC : (k2L - k2U) * kL = 0 := by
    linear_combination ek2L + ek2U - k2U * hkU + ht
  refine ⟨?_, ?_, ?_⟩
  · have h := (mul_eq_zero.mp hA).resolve_right hkk
    linarith
  · have h := (mul_eq_zero.mp hB).resolve_right hkk
    linarith
  · have h := (mul_eq_zero.mp hC).resolve_right hkL
    linarith

/-! ### C, D, E at a state -/

/-- The diamond at a state with a tie m, m + |k| and the D1 inequality. -/
theorem diamond_state (n : ℤ) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (s : State) (hv : Valid n s)
    (hab : IsCoprime s.a s.b) (hk : s.k ≠ 0) (hkn : s.k ^ 2 < n) (m : ℤ) (hb1 : BestIn n s m)
    (hb2 : BestIn n s (m + |s.k|)) (hD1 : |s.k| < |(step n m s).k|) :
    (∀ x, BestIn n (step n m s) x → x = m + |s.k|) ∧
    (∀ x, BestIn n (step n (m + |s.k|) s) x → x = m) ∧
    |(step n (m + |s.k|) s).k| = |(step n m s).k| ∧ 2 ≤ |(step n m s).k| ∧
    (step n (m + |s.k|) (step n m s)).k = (step n m (step n (m + |s.k|) s)).k ∧
    (step n (m + |s.k|) (step n m s)).a = -(step n m (step n (m + |s.k|) s)).a ∧
    (step n (m + |s.k|) (step n m s)).b = -(step n m (step n (m + |s.k|) s)).b := by
  have hK : 0 < |s.k| := abs_pos.mpr hk
  obtain ⟨-, hmn, ht⟩ := distinct_best n s hv hab hk m (m + |s.k|) hb1 hb2 (by linarith)
  have hbk := coprime_b_k n s hv hab
  obtain ⟨h3L, h1L⟩ := divides_of_coprime n _ _ _ _ hv hbk hb1.2.1
  obtain ⟨h3U, h1U⟩ := divides_of_coprime n _ _ _ _ hv hbk hb2.2.1
  have eaL : (step n m s).a * s.k = s.a * m + n * s.b := Int.ediv_mul_cancel h1L
  have ebL : (step n m s).b * s.k = s.a + s.b * m := Int.ediv_mul_cancel hb1.2.1
  have ekL : (step n m s).k * s.k = m ^ 2 - n := Int.ediv_mul_cancel h3L
  have eaU : (step n (m + |s.k|) s).a * s.k = s.a * (m + |s.k|) + n * s.b := Int.ediv_mul_cancel h1U
  have ebU : (step n (m + |s.k|) s).b * s.k = s.a + s.b * (m + |s.k|) := Int.ediv_mul_cancel hb2.2.1
  have ekU : (step n (m + |s.k|) s).k * s.k = (m + |s.k|) ^ 2 - n := Int.ediv_mul_cancel h3U
  obtain ⟨hvL, habL, hkL, -⟩ := inv_step n hsq s m hv hab hk hkn hb1
  obtain ⟨hvU, habU, -, -⟩ := inv_step n hsq s (m + |s.k|) hv hab hk hkn hb2
  have hneg : m ^ 2 - n < 0 := by linarith
  have hp : |(step n m s).k| * |s.k| = n - m ^ 2 := by
    rw [← abs_mul, ekL, abs_of_neg hneg]
    ring
  have hkU : (step n (m + |s.k|) s).k = -(step n m s).k :=
    mul_right_cancel₀ hk (by linear_combination ekU + ekL + ht)
  have hKU : |(step n (m + |s.k|) s).k| = |(step n m s).k| := by rw [hkU, abs_neg]
  have hK' : 0 < |(step n m s).k| := abs_pos.mpr hkL
  have h2K := tie_two n _ _ m hK hp ht
  have h4 := tie_four n _ _ m hp h2K
  have hstrict : 4 * |s.k| ^ 2 + |(step n m s).k| ^ 2 < 4 * n := by
    nlinarith [mul_pos hK (sub_pos.mpr hD1), mul_pos hK' (sub_pos.mpr hD1)]
  have hdyL : (step n m s).k ∣ (step n m s).a + (step n m s).b * (m + |s.k|) := by
    rw [class_shift n m s hv hab hk hb1.2.1]
    have hx : |(step n m s).k| ∣ m + (m + |s.k|) := ⟨2, by linarith⟩
    exact (abs_dvd _ _).mp hx
  have hdyU : (step n (m + |s.k|) s).k ∣
      (step n (m + |s.k|) s).a + (step n (m + |s.k|) s).b * m := by
    rw [class_shift n (m + |s.k|) s hv hab hk hb2.2.1]
    have hx : |(step n (m + |s.k|) s).k| ∣ m + |s.k| + m := ⟨2, by linarith⟩
    exact (abs_dvd _ _).mp hx
  have fL : ∀ x, BestIn n (step n m s) x → x = m + |s.k| := fun x hx =>
    forced n (step n m s) hvL habL _ _ (m + |s.k|) 1 rfl hK' hK (by linarith [hb1.1]) (Or.inl rfl)
      (by linear_combination ht - hp) hstrict hdyL x hx
  have fU : ∀ x, BestIn n (step n (m + |s.k|) s) x → x = m := fun x hx =>
    forced n (step n (m + |s.k|) s) hvU habU _ _ m (-1) hKU hK' hK hb1.1 (Or.inr rfl)
      (by linear_combination hp) hstrict hdyU x hx
  have h2 : 2 ≤ |(step n m s).k| := by omega
  have hbkL := coprime_b_k n _ hvL habL
  obtain ⟨h3L2, h1L2⟩ := divides_of_coprime n _ _ _ _ hvL hbkL hdyL
  have hbkU := coprime_b_k n _ hvU habU
  obtain ⟨h3U2, h1U2⟩ := divides_of_coprime n _ _ _ _ hvU hbkU hdyU
  have ea2L : (step n (m + |s.k|) (step n m s)).a * (step n m s).k =
      (step n m s).a * (m + |s.k|) + n * (step n m s).b := Int.ediv_mul_cancel h1L2
  have eb2L : (step n (m + |s.k|) (step n m s)).b * (step n m s).k =
      (step n m s).a + (step n m s).b * (m + |s.k|) := Int.ediv_mul_cancel hdyL
  have ek2L : (step n (m + |s.k|) (step n m s)).k * (step n m s).k = (m + |s.k|) ^ 2 - n :=
    Int.ediv_mul_cancel h3L2
  have ea2U : (step n m (step n (m + |s.k|) s)).a * (step n (m + |s.k|) s).k =
      (step n (m + |s.k|) s).a * m + n * (step n (m + |s.k|) s).b := Int.ediv_mul_cancel h1U2
  have eb2U : (step n m (step n (m + |s.k|) s)).b * (step n (m + |s.k|) s).k =
      (step n (m + |s.k|) s).a + (step n (m + |s.k|) s).b * m := Int.ediv_mul_cancel hdyU
  have ek2U : (step n m (step n (m + |s.k|) s)).k * (step n (m + |s.k|) s).k = m ^ 2 - n :=
    Int.ediv_mul_cancel h3U2
  obtain ⟨ha2, hb2', hk2⟩ := diamond_coords n s.a s.b s.k m (|s.k|) _ _ _ _ _ _ _ _ _ _ _ _ hk hkL
    eaL ebL eaU ebU ht hkU ea2L eb2L ek2L ea2U eb2U ek2U
  exact ⟨fL, fU, hKU, h2, hk2, ha2, hb2'⟩

/-! ### F. The packaged diamond for an admissible run -/

/-- Two distinct best multipliers at time t of an admissible run: each middle state has a unique best
multiplier, the middle |k| agree and are at least 2, and the end states have equal k and opposite (a, b). -/
theorem diamond_run (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (t : ℕ) (m1 m2 : ℤ) (hb1 : BestIn n (X t) m1)
    (hb2 : BestIn n (X t) m2) (hne : m1 ≠ m2) :
    ∃ f1 f2 : ℤ, (∀ x, BestIn n (step n m1 (X t)) x → x = f1) ∧
      (∀ x, BestIn n (step n m2 (X t)) x → x = f2) ∧
      |(step n m1 (X t)).k| = |(step n m2 (X t)).k| ∧ 2 ≤ |(step n m1 (X t)).k| ∧
      (step n f1 (step n m1 (X t))).k = (step n f2 (step n m2 (X t))).k ∧
      (step n f1 (step n m1 (X t))).a = -(step n f2 (step n m2 (X t))).a ∧
      (step n f1 (step n m1 (X t))).b = -(step n f2 (step n m2 (X t))).b := by
  have hX' : X 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (X t) (M t)) ∧
      (∀ t, X (t + 1) = step n (M t) (X t)) := hX
  obtain ⟨h0, hbest, hstep⟩ := hX'
  obtain ⟨hv, hab, hk, hkn⟩ := run_inv n hn hsq X M h0 hbest hstep t
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨hm2, -, -⟩ := distinct_best n (X t) hv hab hk m1 m2 hb1 hb2 hlt
    subst hm2
    obtain ⟨fL, fU, hKU, h2, hk2, ha2, hb2'⟩ := diamond_state n hsq (X t) hv hab hk hkn m1 hb1 hb2
      (tie_lt n hn hsq X M hX t m1 hb1 hb2)
    exact ⟨_, _, fL, fU, hKU.symm, h2, hk2, ha2, hb2'⟩
  · obtain ⟨hm1, -, -⟩ := distinct_best n (X t) hv hab hk m2 m1 hb2 hb1 hlt
    subst hm1
    obtain ⟨fL, fU, hKU, h2, hk2, ha2, hb2'⟩ := diamond_state n hsq (X t) hv hab hk hkn m2 hb2 hb1
      (tie_lt n hn hsq X M hX t m2 hb2 hb1)
    refine ⟨_, _, fU, fL, hKU, ?_, hk2.symm, ?_, ?_⟩
    · rw [hKU]
      exact h2
    · rw [ha2, neg_neg]
    · rw [hb2', neg_neg]

end GanitaPramana.ChakravalaTieLocal

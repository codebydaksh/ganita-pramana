/-
Option 1B: the historical cube rule at the first odd norm-4 state (Vija-ganita 86 and the n = 61 example).
Author: codebydaksh

Candidate extension. Imports Option 1A (ChakravalaShortcut), R2 (ChakravalaVisit) and R1 (ChakravalaNormFour);
changes no existing module.

Let (X, M) be an admissible run (any tie-breaking), n > 25, and u >= 1 a time such that no state at a time
1 <= v < u has k = 1, 4 or -4. Suppose k_u = 4 s (s = +1 or -1) and |a_u| = 2a + 1, |b_u| = 2b + 1 are odd. Put
t = 2a^2 + 2a.
`shortcut_odd4_plus` (s = +1): (c, d) = ((2a+1)(t-1), (2b+1) t), the coordinates of ((A + B sqrt n)/2)^3, is
  Mathlib's fundamental solution.
`shortcut_odd4_minus` (s = -1): (c, d) = ((2a+1)(t+2), (2b+1)(t+1)) solves c^2 - n d^2 = -1, and its square
  (c^2 + n d^2, 2 c d) is Mathlib's fundamental solution.
`bhaskara61`: the n = 61 instance at (39, 5, -4), giving (1766319049, 226153980).

Proof (integer-only). Let eps = (X, Y) be the fundamental solution. psi = eps / theta has doubled coordinates
(C, D) = s (X A - n Y B, Y A - X B): positive, odd, coprime, of norm 4 s. By R1 it is a convergent of a stage with
Q = 4. By R2 and the hypothesis on earlier states it is not before the stage of theta; it is not that stage
(that would give 2 Y = A B, odd); so it is later, whence D >= B (strictly if s = -1). For s = +1 this gives
d < (eps^2).y; for s = -1 it gives 2 c d < (eps^3).y, and (eps^2).x is excluded by n | 1. Mathlib's
eq_pow_of_nonneg and y_strictMono then force the exponent 1.
Not covered here: n <= 25 (odd norm-4 states need n = 5 mod 8: n = 5, 13, 21), and the claim that every run
for n = 61 reaches (39, 5, -4) as its first such state.
R07: s = -1 chain moved to `minus_chain` (attempt 6 failed: wrong certificate sign, heartbeat exhaustion).
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaShortcut
import GanitaPramana.ChakravalaVisit
import GanitaPramana.ChakravalaNormFour

set_option maxHeartbeats 1000000

namespace GanitaPramana.ChakravalaOddFour
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaCF GanitaPramana.PellMin GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaSteps
  GanitaPramana.ChakravalaShortcut GanitaPramana.ChakravalaVisit GanitaPramana.ChakravalaNormFour

/-! ### Parity and coprimality -/

theorem not_two_dvd_one {z : ℤ} (h : 1 = 2 * z) : False := by omega

theorem n_odd (a b n : ℤ)
    (h : (2 * a + 1) ^ 2 - n * (2 * b + 1) ^ 2 = 4 ∨ (2 * a + 1) ^ 2 - n * (2 * b + 1) ^ 2 = -4) :
    ∃ c, n = 2 * c + 1 := by
  rcases Int.even_or_odd' n with ⟨c, hc | hc⟩
  · exfalso
    subst hc
    rcases h with h | h
    · exact not_two_dvd_one (z := 2 - 2 * a ^ 2 - 2 * a + c * (2 * b + 1) ^ 2) (by linear_combination h)
    · exact not_two_dvd_one (z := -2 - 2 * a ^ 2 - 2 * a + c * (2 * b + 1) ^ 2) (by linear_combination h)
  · exact ⟨c, hc⟩

theorem opp_parity (X Y c : ℤ) (h : X ^ 2 - (2 * c + 1) * Y ^ 2 = 1) : ∃ e, X + Y = 2 * e + 1 := by
  rcases Int.even_or_odd' Y with ⟨t, ht | ht⟩ <;> rcases Int.even_or_odd' X with ⟨w, hw | hw⟩ <;>
    subst ht <;> subst hw
  · exact (not_two_dvd_one (z := 2 * w ^ 2 - 2 * (2 * c + 1) * t ^ 2) (by linear_combination -h)).elim
  · exact ⟨w + t, by ring⟩
  · exact ⟨w + t, by ring⟩
  · exact (not_two_dvd_one (z := 2 * w ^ 2 + 2 * w - (2 * c + 1) * (2 * t ^ 2 + 2 * t) - c)
      (by linear_combination -h)).elim

theorem psi_odd (X Y a b c e : ℤ) (he : X + Y = 2 * e + 1) :
    ∃ k, X * (2 * a + 1) - (2 * c + 1) * Y * (2 * b + 1) = 2 * k + 1 := by
  have hX : X = 2 * e + 1 - Y := by linarith
  subst hX
  exact ⟨2 * e * a + e + a - Y * (a + 2 * b * c + b + c + 1), by ring⟩

/-- An odd C with C^2 - n D^2 = 4 or -4 is coprime to D (explicit Bezout coefficients). -/
theorem odd_coprime (C D n k : ℤ) (hk : C = 2 * k + 1)
    (hN : C ^ 2 - n * D ^ 2 = 4 ∨ C ^ 2 - n * D ^ 2 = -4) : IsCoprime C D := by
  rcases hN with h | h
  · exact ⟨C - 4 * k + k ^ 2 * C, -(n * k ^ 2 * D), by linear_combination k ^ 2 * h + (C - 2 * k + 1) * hk⟩
  · exact ⟨C - 4 * k - k ^ 2 * C, n * k ^ 2 * D, by linear_combination -(k ^ 2 * h) + (C - 2 * k + 1) * hk⟩

/-! ### Cube identities -/

theorem cube_plus (a B n : ℤ) (h : (2 * a + 1) ^ 2 - n * B ^ 2 = 4) :
    ((2 * a + 1) * (2 * a ^ 2 + 2 * a - 1)) ^ 2 - n * (B * (2 * a ^ 2 + 2 * a)) ^ 2 = 1 := by
  linear_combination (2 * a ^ 2 + 2 * a) ^ 2 * h

theorem cube_minus (a B n : ℤ) (h : (2 * a + 1) ^ 2 - n * B ^ 2 = -4) :
    ((2 * a + 1) * (2 * a ^ 2 + 2 * a + 2)) ^ 2 - n * (B * (2 * a ^ 2 + 2 * a + 1)) ^ 2 = -1 := by
  linear_combination (2 * a ^ 2 + 2 * a + 1) ^ 2 * h

theorem square_of_neg (c d n : ℤ) (h : c ^ 2 - n * d ^ 2 = -1) :
    (c ^ 2 + n * d ^ 2) ^ 2 - n * (2 * c * d) ^ 2 = 1 := by
  linear_combination (c ^ 2 - n * d ^ 2 - 1) * h

/-! ### The partner psi = eps / theta -/

theorem lt_of_sq_diff (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p * p - q * q) : q < p := by
  by_contra hc
  have := mul_le_mul (not_lt.mp hc) (not_lt.mp hc) hp hq
  linarith

theorem lt_of_mul_self_lt (p q : ℤ) (hq : 0 ≤ q) (h : p * p < q * q) : p < q := by
  by_contra hc
  have hc' := not_lt.mp hc
  have := mul_le_mul hc' hc' hq (le_trans hq hc')
  linarith

theorem psi_plus (n X Y A B : ℤ) (hn : 0 < n) (hε : X ^ 2 - n * Y ^ 2 = 1) (hθ : A ^ 2 - n * B ^ 2 = 4)
    (hX : 1 ≤ X) (hA : 1 ≤ A) (hB : 1 ≤ B) (hBY : B ≤ Y) :
    (X * A - n * Y * B) ^ 2 - n * (Y * A - X * B) ^ 2 = 4 ∧ 0 < X * A - n * Y * B ∧
      0 < Y * A - X * B := by
  refine ⟨by linear_combination (A ^ 2 - n * B ^ 2) * hε + hθ, ?_, ?_⟩
  · have e : X * A * (X * A) - n * Y * B * (n * Y * B) = 4 * n * Y ^ 2 + n * B ^ 2 + 4 := by
      linear_combination X ^ 2 * hθ + (n * B ^ 2 + 4) * hε
    have h1 : 0 ≤ n * Y ^ 2 := mul_nonneg hn.le (sq_nonneg Y)
    have h2 : 0 ≤ n * B ^ 2 := mul_nonneg hn.le (sq_nonneg B)
    have := lt_of_sq_diff (X * A) (n * Y * B) (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg hn.le (by linarith)) (by linarith)) (by rw [e]; linarith)
    linarith
  · have e : Y * A * (Y * A) - X * B * (X * B) = 4 * Y ^ 2 - B ^ 2 := by
      linear_combination Y ^ 2 * hθ - B ^ 2 * hε
    have hBB : B * B ≤ Y * Y := mul_le_mul hBY hBY (by linarith) (by linarith)
    have hYY : 1 ≤ Y * Y := by nlinarith
    have := lt_of_sq_diff (Y * A) (X * B) (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith)) (by rw [e]; nlinarith)
    linarith

theorem psi_minus (n X Y A B : ℤ) (hn : 0 < n) (hε : X ^ 2 - n * Y ^ 2 = 1) (hθ : A ^ 2 - n * B ^ 2 = -4)
    (hX : 1 ≤ X) (hA : 1 ≤ A) (hB : 1 ≤ B) (hBY : B ≤ Y) :
    (n * Y * B - X * A) ^ 2 - n * (X * B - Y * A) ^ 2 = -4 ∧ 0 < n * Y * B - X * A ∧
      0 < X * B - Y * A := by
  refine ⟨by linear_combination (A ^ 2 - n * B ^ 2) * hε + hθ, ?_, ?_⟩
  · have e : n * Y * B * (n * Y * B) - X * A * (X * A) = 4 * n * Y ^ 2 - n * B ^ 2 + 4 := by
      linear_combination -(X ^ 2 * hθ) - (n * B ^ 2 - 4) * hε
    have hBB : B * B ≤ Y * Y := mul_le_mul hBY hBY (by linarith) (by linarith)
    have h1 : n * (B * B) ≤ n * (Y * Y) := mul_le_mul_of_nonneg_left hBB hn.le
    have h2 : 0 ≤ n * (Y * Y) := mul_nonneg hn.le (mul_self_nonneg Y)
    have := lt_of_sq_diff (n * Y * B) (X * A) (mul_nonneg (mul_nonneg hn.le (by linarith)) (by linarith))
      (mul_nonneg (by linarith) (by linarith)) (by rw [e]; nlinarith)
    linarith
  · have e : X * B * (X * B) - Y * A * (Y * A) = B ^ 2 + 4 * Y ^ 2 := by
      linear_combination B ^ 2 * hε - Y ^ 2 * hθ
    have := lt_of_sq_diff (X * B) (Y * A) (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith)) (by rw [e]; nlinarith)
    linarith

/-! ### Mathlib: a solution below eps^2 (or eps^3, not eps^2) is eps -/

theorem eq_of_lt_sq {n : ℤ} (ε σ : Pell.Solution₁ n) (hε : Pell.IsFundamental ε) (hx : 0 < σ.x)
    (hy : 0 < σ.y) (hlt : σ.y < (ε * ε).y) : σ = ε := by
  obtain ⟨m, hm⟩ := Pell.IsFundamental.eq_pow_of_nonneg hε hx hy.le
  match m, hm with
  | 0, hm =>
    rw [pow_zero] at hm
    rw [hm, Pell.Solution₁.y_one] at hy
    exact absurd hy (lt_irrefl 0)
  | 1, hm => rw [hm, pow_one]
  | m + 2, hm =>
    exfalso
    have hs := hε.y_strictMono.monotone (show ((2 : ℕ) : ℤ) ≤ ((m + 2 : ℕ) : ℤ) by push_cast; omega)
    simp only [zpow_natCast] at hs
    rw [pow_two, ← hm] at hs
    linarith

theorem eq_of_lt_cube {n : ℤ} (ε σ : Pell.Solution₁ n) (hε : Pell.IsFundamental ε) (hx : 0 < σ.x)
    (hy : 0 < σ.y) (hlt : σ.y < (ε * ε * ε).y) (hne : σ ≠ ε * ε) : σ = ε := by
  obtain ⟨m, hm⟩ := Pell.IsFundamental.eq_pow_of_nonneg hε hx hy.le
  match m, hm with
  | 0, hm =>
    rw [pow_zero] at hm
    rw [hm, Pell.Solution₁.y_one] at hy
    exact absurd hy (lt_irrefl 0)
  | 1, hm => rw [hm, pow_one]
  | 2, hm => exact (hne (by rw [hm, pow_two])).elim
  | m + 3, hm =>
    exfalso
    have hs := hε.y_strictMono.monotone (show ((3 : ℕ) : ℤ) ≤ ((m + 3 : ℕ) : ℤ) by push_cast; omega)
    simp only [zpow_natCast] at hs
    rw [pow_three', ← hm] at hs
    linarith

/-! ### Facts along the run -/

/-- The fundamental solution, the coordinates of the state at time u, and the location of any positive coprime
pair of norm +-4 relative to that state. -/
theorem setup (n : ℤ) (hn25 : 25 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u)
    (hbefore : ∀ v, 1 ≤ v → v < u → (X v).k ≠ 1 ∧ (X v).k ≠ 4 ∧ (X v).k ≠ -4)
    (hk : (X u).k = 4 ∨ (X u).k = -4) :
    ∃ ε : Pell.Solution₁ n, Pell.IsFundamental ε ∧
      ((X u).b.natAbs : ℤ) ≤ ε.y ∧ 1 ≤ ((X u).b.natAbs : ℤ) ∧
      ((X u).a.natAbs : ℤ) ^ 2 - n * ((X u).b.natAbs : ℤ) ^ 2 = (X u).k ∧
      ∀ C D : ℤ, 0 < C → 0 < D → IsCoprime C D → (C ^ 2 - n * D ^ 2 = 4 ∨ C ^ 2 - n * D ^ 2 = -4) →
        (C = ((X u).a.natAbs : ℤ) ∧ D = ((X u).b.natAbs : ℤ)) ∨
        (((X u).a.natAbs : ℤ) ≤ C ∧ ((X u).b.natAbs : ℤ) ≤ D ∧
          ((X u).a.natAbs : ℤ) + ((X u).b.natAbs : ℤ) < C + D) := by
  have hn1 : 1 < n := by linarith
  obtain ⟨hr1', hr2⟩ := ChakravalaProgram.isqrt_bounds n (by linarith)
  have hr1 : ((isqrt n.toNat : ℕ) : ℤ) ^ 2 < n := lt_of_le_of_ne hr1' (hsq _)
  set r : ℤ := ((isqrt n.toNat : ℕ) : ℤ)
  have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn1 hr1 hr2]
  obtain ⟨T, hT1, hTk, -, hsol, hfund⟩ := run_fundamental n hn1 hsq X M hX
  have huT : u < T := by
    by_contra hc
    rcases (show T < u ∨ T = u by omega) with h | h
    · exact (hbefore T hT1 h).1 hTk
    · subst h
      rcases hk with h | h <;> rw [h] at hTk <;> norm_num at hTk
  obtain ⟨i, hri, hui, -, -⟩ := run_visit n r hn1 hsq hr1 hr2 X M hX u
  obtain ⟨j, hrj, -, -, -⟩ := run_visit n r hn1 hsq hr1 hr2 X M hX T
  have hci := stage_count n r hn1 hsq hr1 hr2 X M hX u i hri
  have hcj := stage_count n r hn1 hsq hr1 hr2 X M hX T j hrj
  have hsk := skipCount_mono n r X huT.le
  have hij : i < j := by omega
  obtain ⟨kk, rfl⟩ : ∃ kk, j = i + kk := ⟨j - i, by omega⟩
  obtain ⟨e, he, hs⟩ := id hri
  obtain ⟨e', he', hs'⟩ := hrj
  obtain ⟨-, hpi, hqi, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 i
  obtain ⟨-, -, hqj, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 (i + kk)
  have hA : ((X u).a.natAbs : ℤ) = (PellCF.cf n r i).p1 := by rw [hs]; exact natAbs_pm e _ he hpi
  have hB : ((X u).b.natAbs : ℤ) = (PellCF.cf n r i).q1 := by rw [hs]; exact natAbs_pm e _ he hqi
  have hQ : ((X T).b.natAbs : ℤ) = (PellCF.cf n r (i + kk)).q1 := by
    rw [hs']; exact natAbs_pm e' _ he' hqj
  refine ⟨Pell.Solution₁.mk _ _ hsol, hfund, ?_, ?_, ?_, ?_⟩
  · rw [Pell.Solution₁.y_mk, hB, hQ]; exact q1_mono n r hn1 hr1 hr2 i kk
  · rw [hB]; exact q1_ge_one n r hn1 hr1 hr2 i (by omega)
  · obtain ⟨hv, -, -, -⟩ := run_inv n hn1 hsq X M hX.1 hX.2.1 hX.2.2 u
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact hv
  · intro C D hC hD hcop hN
    obtain ⟨l, hl1, hl2⟩ := norm4_convergent n r (by linarith) hr1 hr2 C D hC hD hcop hN
    have hIl := PellCF.inv_cf n r l
    unfold PellCF.Inv at hIl
    obtain ⟨-, hnl, -, -, -⟩ := hIl
    rw [← hl1, ← hl2, PellCF.s_cf] at hnl
    have hQp := Q_pos n r hr1 hr2 l
    have hQl : (PellCF.cf n r l).Q = 4 := by
      rcases sgn_cases l with hs1 | hs1 <;> rw [hs1] at hnl <;> rcases hN with h | h <;> linarith
    have hl0 : l ≠ 0 := by
      rintro rfl
      have h0 : (PellCF.cf n r 0).q1 = 0 := rfl
      rw [h0] at hl2
      linarith
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rcases lt_trichotomy (l' + 1) i with hlt | heq | hgt
    · exfalso
      obtain ⟨i2, hri2, -, hvis⟩ := run_visit_q4 n r hn1 hn25 hsq hr1 hr2 X M hX u
      have hii := rep_unique n r hn1 hr1 hr2 hri hri2
      obtain ⟨v, hv1, hvu, hrv⟩ := hvis l' (by omega) hQl
      have hkv := rep_k hrv
      rw [hQl] at hkv
      obtain ⟨-, h4, hm4⟩ := hbefore v hv1 hvu
      rcases sgn_cases (l' + 1) with hs1 | hs1 <;> rw [hs1] at hkv
      · exact h4 (by linarith)
      · exact hm4 (by linarith)
    · left
      rw [hA, hB, hl1, hl2, heq]
      exact ⟨rfl, rfl⟩
    · right
      obtain ⟨m, hm⟩ : ∃ m, l' + 1 = i + m := ⟨l' + 1 - i, by omega⟩
      rw [hm] at hl1 hl2
      have hst : (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 <
          (PellCF.cf n r (i + m)).p1 + (PellCF.cf n r (i + m)).q1 :=
        (strictMono_nat_of_lt_succ (f := fun t => (PellCF.cf n r t).p1 + (PellCF.cf n r t).q1)
          (sum_lt n r hn1 hr1 hr2)) (show i < i + m by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hA, hl1]; exact p1_mono n r hn1 hr1 hr2 i m
      · rw [hB, hl2]; exact q1_mono n r hn1 hr1 hr2 i m
      · rw [hA, hB, hl1, hl2]; exact hst

/-! ### The cube rule -/

/-- Option 1B, k = +4. -/
theorem shortcut_odd4_plus (n : ℤ) (hn25 : 25 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u)
    (hbefore : ∀ v, 1 ≤ v → v < u → (X v).k ≠ 1 ∧ (X v).k ≠ 4 ∧ (X v).k ≠ -4)
    (hk : (X u).k = 4) (a b : ℤ) (ha : ((X u).a.natAbs : ℤ) = 2 * a + 1)
    (hb : ((X u).b.natAbs : ℤ) = 2 * b + 1) :
    ∃ h : ((2 * a + 1) * (2 * a ^ 2 + 2 * a - 1)) ^ 2 - n * ((2 * b + 1) * (2 * a ^ 2 + 2 * a)) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨ε, hε, hBY, hB1, hAB, hloc⟩ := setup n hn25 hsq X M hX u hu hbefore (Or.inl hk)
  have ha0 : 0 ≤ 2 * a + 1 := by rw [← ha]; positivity
  rw [ha, hb, hk] at hAB
  rw [hb] at hBY hB1
  rw [ha, hb] at hloc
  have hεn : ε.x ^ 2 - n * ε.y ^ 2 = 1 := ε.prop
  have hX1 : 1 < ε.x := hε.1
  have hY1 : 0 < ε.y := hε.2.1
  have hn0 : 0 < n := by linarith
  obtain ⟨c, hc⟩ := n_odd a b n (Or.inl hAB)
  have hεn' : ε.x ^ 2 - (2 * c + 1) * ε.y ^ 2 = 1 := by rw [← hc]; exact hεn
  obtain ⟨e, he⟩ := opp_parity ε.x ε.y c hεn'
  have ha1 : 1 ≤ a := by
    by_contra hc'
    have h0 : a = 0 := by omega
    subst h0
    nlinarith [mul_pos hn0 (pow_pos (show (0 : ℤ) < 2 * b + 1 by linarith) 2)]
  obtain ⟨hψN, hC, hD⟩ := psi_plus n ε.x ε.y (2 * a + 1) (2 * b + 1) hn0 hεn hAB (by linarith)
    (by linarith) hB1 hBY
  obtain ⟨kc, hkc⟩ := psi_odd ε.x ε.y a b c e he
  rw [← hc] at hkc
  have hcop := odd_coprime _ _ n kc hkc (Or.inl hψN)
  rcases hloc _ _ hC hD hcop (Or.inl hψN) with ⟨hCA, hDB⟩ | ⟨-, hBD, -⟩
  · exfalso
    have h4 : 4 * ε.y = 2 * ((2 * a + 1) * (2 * b + 1)) := by
      linear_combination (2 * b + 1) * hCA + (2 * a + 1) * hDB - ε.y * hAB
    have hP' : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    generalize (2 * a + 1) * (2 * b + 1) = P at h4 hP'
    generalize 2 * a * b + a + b = w at hP'
    omega
  · have h1 : (ε.x + 1) * (2 * b + 1) ≤ ε.y * (2 * a + 1) := by linarith
    have hsq' := mul_le_mul h1 h1 (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg hY1.le (by linarith))
    have e1 : ε.y * (2 * a + 1) * (ε.y * (2 * a + 1)) = n * ε.y ^ 2 * (2 * b + 1) ^ 2 + 4 * ε.y ^ 2 := by
      linear_combination ε.y ^ 2 * hAB
    have e2 : ε.x ^ 2 * (2 * b + 1) ^ 2 = n * ε.y ^ 2 * (2 * b + 1) ^ 2 + (2 * b + 1) ^ 2 := by
      linear_combination (2 * b + 1) ^ 2 * hεn
    have hstar : (2 * ε.x + 2) * (2 * b + 1) ^ 2 ≤ 4 * ε.y ^ 2 := by nlinarith
    have hn2 := mul_le_mul_of_nonneg_left hstar hn0.le
    have e3 : n * ε.y ^ 2 = ε.x ^ 2 - 1 := by linarith
    have h5 : (2 * ε.x + 2) * (n * (2 * b + 1) ^ 2) ≤ (2 * ε.x + 2) * (2 * ε.x - 2) := by nlinarith
    have h6 : n * (2 * b + 1) ^ 2 ≤ 2 * ε.x - 2 := le_of_mul_le_mul_left h5 (by linarith)
    have ht : 2 * (2 * a ^ 2 + 2 * a) ≤ 2 * ε.x + 1 := by nlinarith
    have ht2 : 2 * a ^ 2 + 2 * a ≤ ε.x := by
      generalize 2 * a ^ 2 + 2 * a = t at ht ⊢
      omega
    have ht0 : 0 ≤ 2 * a ^ 2 + 2 * a := by nlinarith
    have hd : (2 * b + 1) * (2 * a ^ 2 + 2 * a) ≤ ε.y * ε.x := mul_le_mul hBY ht2 ht0 hY1.le
    have hcp : 0 < (2 * a + 1) * (2 * a ^ 2 + 2 * a - 1) := mul_pos (by linarith) (by nlinarith)
    have hdp : 0 < (2 * b + 1) * (2 * a ^ 2 + 2 * a) := mul_pos (by linarith) (by nlinarith)
    have hcube := cube_plus a (2 * b + 1) n hAB
    refine ⟨hcube, ?_⟩
    have hσ := eq_of_lt_sq ε (Pell.Solution₁.mk _ _ hcube) hε
      (by rw [Pell.Solution₁.x_mk]; exact hcp) (by rw [Pell.Solution₁.y_mk]; exact hdp)
      (by
        rw [Pell.Solution₁.y_mk, Pell.Solution₁.y_mul]
        have hxy : 0 < ε.x * ε.y := mul_pos (by linarith) hY1
        nlinarith)
    rw [hσ]
    exact hε

/-! ### The s = -1 inequality chain, in a small context -/

/-- From D > B (the partner lies strictly later), the square of the cube is below eps^3 in y. -/
theorem minus_chain (X Y n A B t : ℤ) (hn0 : 0 < n) (hX1 : 1 < X) (hY1 : 0 < Y) (hB1 : 1 ≤ B)
    (hA1 : 1 ≤ A) (ht0 : 0 ≤ t) (hAt : A ^ 2 = 2 * t + 1) (hεn : X ^ 2 - n * Y ^ 2 = 1)
    (hAB : A ^ 2 - n * B ^ 2 = -4) (hDB : B < X * B - Y * A) :
    2 * (A * (t + 2)) * (B * (t + 1)) < (X * X + n * (Y * Y)) * Y + (X * Y + Y * X) * X := by
  have h1 : Y * A < (X - 1) * B := by linarith
  have hYA0 : 0 ≤ Y * A := mul_nonneg hY1.le (by linarith)
  have hsq : Y * A * (Y * A) < (X - 1) * B * ((X - 1) * B) := mul_lt_mul'' h1 h1 hYA0 hYA0
  have e1 : Y * A * (Y * A) = n * Y ^ 2 * B ^ 2 - 4 * Y ^ 2 := by linear_combination Y ^ 2 * hAB
  have e2 : (X - 1) * B * ((X - 1) * B) = n * Y ^ 2 * B ^ 2 + 2 * B ^ 2 - 2 * X * B ^ 2 := by
    linear_combination B ^ 2 * hεn
  have hstar : (2 * X - 2) * B ^ 2 < 4 * Y ^ 2 := by linarith
  have hn2 : n * ((2 * X - 2) * B ^ 2) < n * (4 * Y ^ 2) := mul_lt_mul_of_pos_left hstar hn0
  have e3 : n * (4 * Y ^ 2) = (2 * X - 2) * (2 * X + 2) := by linear_combination (-4) * hεn
  have e3' : n * ((2 * X - 2) * B ^ 2) = (2 * X - 2) * (n * B ^ 2) := by ring
  have h5 : (2 * X - 2) * (n * B ^ 2) < (2 * X - 2) * (2 * X + 2) := by linarith
  have h6 : n * B ^ 2 < 2 * X + 2 := lt_of_mul_lt_mul_left h5 (by linarith)
  have hA2' : A ^ 2 < 2 * X - 2 := by linarith
  have hA2 : A ^ 2 + 1 ≤ 2 * X - 2 := Int.lt_iff_add_one_le.mp hA2'
  have ht : t + 2 ≤ X := by linarith
  have hB2 : 0 < B ^ 2 := pow_pos (by linarith) 2
  have hm1 : A ^ 2 * B ^ 2 ≤ (2 * X - 3) * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hB2.le
  have e5 : A * B * (A * B) = A ^ 2 * B ^ 2 := by ring
  have e6 : 2 * Y * (2 * Y) = 4 * Y ^ 2 := by ring
  have hAB2 : A * B * (A * B) < 2 * Y * (2 * Y) := by linarith
  have hABlt : A * B < 2 * Y := lt_of_mul_self_lt _ _ (by linarith) hAB2
  have hABpos : 0 < A * B := mul_pos (by linarith) (by linarith)
  have hq : (t + 2) * (t + 1) ≤ X * (X - 1) := mul_le_mul ht (by linarith) (by linarith) (by linarith)
  have hP1 : A * B * ((t + 2) * (t + 1)) ≤ A * B * (X * (X - 1)) := mul_le_mul_of_nonneg_left hq hABpos.le
  have hXX : 0 < X * (X - 1) := mul_pos (by linarith) (by linarith)
  have hP2 : A * B * (X * (X - 1)) < 2 * Y * (X * (X - 1)) := mul_lt_mul_of_pos_right hABlt hXX
  have e4 : n * (Y * Y) * Y = X * X * Y - Y := by linear_combination (-Y) * hεn
  have hYX : Y ≤ X * Y := le_mul_of_one_le_left hY1.le hX1.le
  have e7 : 2 * (A * (t + 2)) * (B * (t + 1)) = 2 * (A * B * ((t + 2) * (t + 1))) := by ring
  have e8 : (X * X + n * (Y * Y)) * Y + (X * Y + Y * X) * X = 3 * (X * X * Y) + n * (Y * Y) * Y := by ring
  have e9 : 2 * Y * (X * (X - 1)) = 2 * (X * X * Y) - 2 * (X * Y) := by ring
  rw [e7, e8, e4]
  linarith

/-- Option 1B, k = -4. -/
theorem shortcut_odd4_minus (n : ℤ) (hn25 : 25 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u)
    (hbefore : ∀ v, 1 ≤ v → v < u → (X v).k ≠ 1 ∧ (X v).k ≠ 4 ∧ (X v).k ≠ -4)
    (hk : (X u).k = -4) (a b : ℤ) (ha : ((X u).a.natAbs : ℤ) = 2 * a + 1)
    (hb : ((X u).b.natAbs : ℤ) = 2 * b + 1) :
    ∃ h : (((2 * a + 1) * (2 * a ^ 2 + 2 * a + 2)) ^ 2 + n * ((2 * b + 1) * (2 * a ^ 2 + 2 * a + 1)) ^ 2) ^ 2 -
        n * (2 * ((2 * a + 1) * (2 * a ^ 2 + 2 * a + 2)) * ((2 * b + 1) * (2 * a ^ 2 + 2 * a + 1))) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨ε, hε, hBY, hB1, hAB, hloc⟩ := setup n hn25 hsq X M hX u hu hbefore (Or.inr hk)
  have ha0 : 0 ≤ 2 * a + 1 := by rw [← ha]; positivity
  rw [ha, hb, hk] at hAB
  rw [hb] at hBY hB1
  rw [ha, hb] at hloc
  have hεn : ε.x ^ 2 - n * ε.y ^ 2 = 1 := ε.prop
  have hX1 : 1 < ε.x := hε.1
  have hY1 : 0 < ε.y := hε.2.1
  have hn0 : 0 < n := by linarith
  have ha1 : 0 ≤ a := by omega
  obtain ⟨c, hc⟩ := n_odd a b n (Or.inr hAB)
  have hεn' : ε.x ^ 2 - (2 * c + 1) * ε.y ^ 2 = 1 := by rw [← hc]; exact hεn
  obtain ⟨e, he⟩ := opp_parity ε.x ε.y c hεn'
  obtain ⟨hψN, hC, hD⟩ := psi_minus n ε.x ε.y (2 * a + 1) (2 * b + 1) hn0 hεn hAB (by linarith)
    (by linarith) hB1 hBY
  obtain ⟨kc, hkc⟩ := psi_odd ε.x ε.y a b c e he
  rw [← hc] at hkc
  have hkc' : n * ε.y * (2 * b + 1) - ε.x * (2 * a + 1) = 2 * (-kc - 1) + 1 := by linarith
  have hcop := odd_coprime _ _ n (-kc - 1) hkc' (Or.inr hψN)
  rcases hloc _ _ hC hD hcop (Or.inr hψN) with ⟨hCA, hDB⟩ | ⟨-, hBD, hsum⟩
  · exfalso
    have h4 : 4 * ε.y = 2 * ((2 * a + 1) * (2 * b + 1)) := by
      linear_combination (2 * b + 1) * hCA + (2 * a + 1) * hDB + ε.y * hAB
    have hP' : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    generalize (2 * a + 1) * (2 * b + 1) = P at h4 hP'
    generalize 2 * a * b + a + b = w at hP'
    omega
  · -- strictness: D = B would force C = A
    have hDB : 2 * b + 1 < ε.x * (2 * b + 1) - ε.y * (2 * a + 1) := by
      rcases lt_or_eq_of_le hBD with h | h
      · exact h
      · exfalso
        rw [← h] at hψN
        have hlt : 2 * a + 1 < n * ε.y * (2 * b + 1) - ε.x * (2 * a + 1) := by linarith
        have hm := mul_lt_mul'' hlt hlt (by linarith) (by linarith)
        linarith
    have ht0 : 0 ≤ 2 * a ^ 2 + 2 * a := add_nonneg (by positivity) (by linarith)
    have hchain := minus_chain ε.x ε.y n (2 * a + 1) (2 * b + 1) (2 * a ^ 2 + 2 * a) hn0 hX1 hY1 hB1
      (by linarith) ht0 (by ring) hεn hAB hDB
    have hcm := cube_minus a (2 * b + 1) n hAB
    have hcp : 0 < (2 * a + 1) * (2 * a ^ 2 + 2 * a + 2) := mul_pos (by linarith) (by linarith)
    have hdp : 0 < (2 * b + 1) * (2 * a ^ 2 + 2 * a + 1) := mul_pos (by linarith) (by linarith)
    have hsqn := square_of_neg _ _ n hcm
    refine ⟨hsqn, ?_⟩
    have hσ := eq_of_lt_cube ε (Pell.Solution₁.mk _ _ hsqn) hε
      (by
        rw [Pell.Solution₁.x_mk]
        have hc2 : 0 < ((2 * a + 1) * (2 * a ^ 2 + 2 * a + 2)) ^ 2 := pow_pos hcp 2
        have hd2 : 0 ≤ n * ((2 * b + 1) * (2 * a ^ 2 + 2 * a + 1)) ^ 2 := mul_nonneg hn0.le (sq_nonneg _)
        linarith)
      (by rw [Pell.Solution₁.y_mk]; exact mul_pos (mul_pos two_pos hcp) hdp)
      (by
        rw [Pell.Solution₁.y_mk]
        simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
        exact hchain)
      (by
        intro h
        have hx := congrArg Pell.Solution₁.x h
        rw [Pell.Solution₁.x_mk, Pell.Solution₁.x_mul] at hx
        have h2 : 2 * (n * (((2 * b + 1) * (2 * a ^ 2 + 2 * a + 1)) ^ 2 - ε.y ^ 2)) = 2 * 1 := by
          linear_combination hx - hcm + hεn
        have h3 := mul_left_cancel₀ (two_ne_zero) h2
        have := Int.le_of_dvd one_pos ⟨_, h3.symm⟩
        linarith)
    rw [hσ]
    exact hε

/-! ### Bhaskara's example n = 61 -/

theorem not_sq_61 : ∀ x : ℤ, x ^ 2 ≠ 61 := by
  intro x hx
  rcases (show x ≤ -8 ∨ (-7 ≤ x ∧ x ≤ 7) ∨ 8 ≤ x by omega) with h | ⟨h1, h2⟩ | h <;> nlinarith

/-- For any admissible run for n = 61 whose state at time 1 has k not in {1, 4, -4} and whose state at time 2 is
(+-39, +-5, -4), the cube rule followed by squaring gives (1766319049, 226153980), the fundamental solution. -/
theorem bhaskara61 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 61 X M)
    (h1 : (X 1).k ≠ 1 ∧ (X 1).k ≠ 4 ∧ (X 1).k ≠ -4) (hk : (X 2).k = -4)
    (ha : ((X 2).a.natAbs : ℤ) = 39) (hb : ((X 2).b.natAbs : ℤ) = 5) :
    ∃ h : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk 1766319049 226153980 h) := by
  have hbefore : ∀ v, 1 ≤ v → v < 2 → (X v).k ≠ 1 ∧ (X v).k ≠ 4 ∧ (X v).k ≠ -4 := by
    intro v hv1 hv2
    have hv : v = 1 := by omega
    subst hv
    exact h1
  obtain ⟨h, hf⟩ := shortcut_odd4_minus 61 (by norm_num) not_sq_61 X M hX 2 (by norm_num) hbefore hk 19 2
    (by rw [ha]; norm_num) (by rw [hb]; norm_num)
  have h' : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by norm_num
  exact ⟨h', isFund_congr h h' (by norm_num) (by norm_num) hf⟩

end GanitaPramana.ChakravalaOddFour

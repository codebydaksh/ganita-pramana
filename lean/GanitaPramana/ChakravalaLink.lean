/-
Module 3, termination, part 3: the halting proof applies to Bhaskara's actual (a, b, k) computation.
Author: codebydaksh

Setting. X t = (a_t, b_t, k_t) are the states of the method (Chakravala.lean), M t the chosen m.
Start from the trivial state X 0 = (1, 0, 1); its best m is the integer nearest sqrt n, so X 1 = (a0, 1, a0^2 - n),
Bhaskara's usual start. At each state the chosen m is "best": k | a + b m, m > 0, and |m^2 - n| is least among
such m (`BestIn`). Each next state is `step n m` of the previous one.

Proved here:
  * `class_iff`: with b prime to k, the allowed m form one class mod k.
  * `class_shift`: after a step with m, the allowed m' are exactly those with k' | m + m'.
  * `run_chain`: the triples (|k_t|, m_t, |k_(t+1)|) form a chain of Bauval steps (part 2's `Succ`),
    starting from a reduced step with first entry 1.
  * `halts_bhaskara`: hence, if n > 1 is not a square and not a sum of two squares, the method reaches
    k = 1 or k = -1 after finitely many steps, with a^2 - n b^2 = k. (If k = -1, Bhaskara's bhavana of the
    state with itself gives k = 1: see `bhavana` in Chakravala.lean.)
Not yet: that the computable `choose` in Chakravala.lean always returns a best m (so that this theorem covers
`chakravala` itself), and n that are sums of two squares. Added 2026-12-07; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaCoprime
import GanitaPramana.ChakravalaHalting2

namespace GanitaPramana.ChakravalaLink
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime

/-- m is a best choice at state s (Bhaskara's rule). -/
def BestIn (n : ℤ) (s : State) (m : ℤ) : Prop :=
  0 < m ∧ s.k ∣ s.a + s.b * m ∧ ∀ x : ℤ, 0 < x → s.k ∣ s.a + s.b * x → |m ^ 2 - n| ≤ |x ^ 2 - n|

theorem class_iff (m : ℤ) (s : State) (hbk : IsCoprime s.b s.k) (h2 : s.k ∣ s.a + s.b * m)
    (x : ℤ) : s.k ∣ s.a + s.b * x ↔ s.k ∣ x - m := by
  have e : s.a + s.b * x = (s.a + s.b * m) + s.b * (x - m) := by ring
  rw [e, dvd_add_right h2]
  exact ⟨fun h => hbk.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

theorem class_shift (n m : ℤ) (s : State) (hv : Valid n s) (hab : IsCoprime s.a s.b) (hk : s.k ≠ 0)
    (h2 : s.k ∣ s.a + s.b * m) (x : ℤ) :
    (step n m s).k ∣ (step n m s).a + (step n m s).b * x ↔ (step n m s).k ∣ m + x := by
  have hbk := coprime_b_k n s hv hab
  obtain ⟨h3, h1⟩ := divides_of_coprime n s.a s.b m s.k hv hbk h2
  have hv' := step_invariant n m s hv hk h1 h2 h3
  have hab' := coprime_step n m s hv hk h1 h2
  have hbk' := coprime_b_k n _ hv' hab'
  have e1 : (step n m s).a * s.k = s.a * m + n * s.b := Int.ediv_mul_cancel h1
  have e2 : (step n m s).b * s.k = s.a + s.b * m := Int.ediv_mul_cancel h2
  have e3 : (step n m s).k * s.k = m ^ 2 - n := Int.ediv_mul_cancel h3
  have key : (step n m s).a + (step n m s).b * x
      = -s.b * (step n m s).k + (step n m s).b * (m + x) := by
    have hz : s.k * ((step n m s).a + (step n m s).b * x
        - (-s.b * (step n m s).k + (step n m s).b * (m + x))) = 0 := by
      linear_combination e1 + x * e2 + s.b * e3 - (m + x) * e2
    have := (mul_eq_zero.mp hz).resolve_left hk
    linarith
  rw [key, dvd_add_right (dvd_mul_left (step n m s).k (-s.b))]
  exact ⟨fun h => hbk'.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

theorem eform {x P Q : ℤ} (hx : x ≠ 0) (h : |x| = P * Q) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = e * P * Q := by
  rcases hx.lt_or_gt with hlt | hgt
  · rw [abs_of_neg hlt] at h
    exact ⟨-1, Or.inr rfl, by linarith⟩
  · rw [abs_of_pos hgt] at h
    exact ⟨1, Or.inl rfl, by linarith⟩

/-- The run's invariants: the equation, coprimality, k nonzero, k^2 < n. -/
theorem run_inv (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX0 : X 0 = ⟨1, 0, 1⟩) (hbest : ∀ t, BestIn n (X t) (M t))
    (hstep : ∀ t, X (t + 1) = step n (M t) (X t)) :
    ∀ t, Valid n (X t) ∧ IsCoprime (X t).a (X t).b ∧ (X t).k ≠ 0 ∧ (X t).k ^ 2 < n := by
  intro t
  induction t with
  | zero =>
    rw [hX0]
    exact ⟨by simp [Valid], isCoprime_one_left, by decide, by simpa using hn⟩
  | succ t ih =>
    obtain ⟨hv, hab, hk, hkn⟩ := ih
    obtain ⟨hm, h2, hb⟩ := hbest t
    have hbk := coprime_b_k n _ hv hab
    obtain ⟨h3, h1⟩ := divides_of_coprime n _ _ _ _ hv hbk h2
    have e3 : (step n (M t) (X t)).k * (X t).k = M t ^ 2 - n := Int.ediv_mul_cancel h3
    have hk' : (step n (M t) (X t)).k ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at e3
      exact hsq (M t) (by linarith)
    have habs : |M t ^ 2 - n| = |(X t).k| * |(step n (M t) (X t)).k| := by
      rw [← e3, abs_mul, mul_comm]
    obtain ⟨e, he, hq⟩ := eform (sub_ne_zero.mpr (hsq (M t))) habs
    have hBest : ChakravalaHalting.Best n |(X t).k| (M t) :=
      ⟨hm, fun x hx hd => hb x hx ((class_iff (M t) (X t) hbk h2 x).mpr ((abs_dvd _ _).mp hd))⟩
    have hkn' : |(X t).k| ^ 2 < n := by rw [sq_abs]; exact hkn
    have h4 := ChakravalaHalting.c2_of_best n _ _ _ e (abs_pos.mpr hk) (abs_pos.mpr hk') hkn' he hq hBest
    have hk2 : 0 < |(X t).k| := abs_pos.mpr hk
    rw [hstep t]
    refine ⟨step_invariant n _ _ hv hk h1 h2 h3, coprime_step n _ _ hv hk h1 h2, hk', ?_⟩
    rw [← sq_abs]
    nlinarith [mul_pos hk2 hk2]

/-- The triples (|k_t|, m_t, |k_(t+1)|) are Bauval steps. -/
theorem run_isStep (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX0 : X 0 = ⟨1, 0, 1⟩) (hbest : ∀ t, BestIn n (X t) (M t))
    (hstep : ∀ t, X (t + 1) = step n (M t) (X t)) (t : ℕ) :
    ChakravalaHalting2.IsStep n (|(X t).k|, M t, |(X (t + 1)).k|) := by
  have inv := run_inv n hn hsq X M hX0 hbest hstep
  obtain ⟨hv, hab, hk, hkn⟩ := inv t
  obtain ⟨_, _, hk', _⟩ := inv (t + 1)
  obtain ⟨hm, h2, hb⟩ := hbest t
  have hbk := coprime_b_k n _ hv hab
  obtain ⟨h3, h1⟩ := divides_of_coprime n _ _ _ _ hv hbk h2
  have e3 : (X (t + 1)).k * (X t).k = M t ^ 2 - n := by
    rw [hstep t]
    exact Int.ediv_mul_cancel h3
  have habs : |M t ^ 2 - n| = |(X t).k| * |(X (t + 1)).k| := by rw [← e3, abs_mul, mul_comm]
  obtain ⟨e, he, hq⟩ := eform (sub_ne_zero.mpr (hsq (M t))) habs
  have hBest : ChakravalaHalting.Best n |(X t).k| (M t) :=
    ⟨hm, fun x hx hd => hb x hx ((class_iff (M t) (X t) hbk h2 x).mpr ((abs_dvd _ _).mp hd))⟩
  have hkn' : |(X t).k| ^ 2 < n := by rw [sq_abs]; exact hkn
  exact ⟨abs_pos.mpr hk, hm, abs_pos.mpr hk', hkn', ⟨e, he, hq⟩,
    ChakravalaHalting.c2_of_best n _ _ _ e (abs_pos.mpr hk) (abs_pos.mpr hk') hkn' he hq hBest⟩

/-- Consecutive triples are Bauval successors. -/
theorem run_succ (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX0 : X 0 = ⟨1, 0, 1⟩) (hbest : ∀ t, BestIn n (X t) (M t))
    (hstep : ∀ t, X (t + 1) = step n (M t) (X t)) (t : ℕ) :
    ChakravalaHalting2.Succ n (|(X t).k|, M t, |(X (t + 1)).k|)
      (|(X (t + 1)).k|, M (t + 1), |(X (t + 1 + 1)).k|) := by
  refine ⟨run_isStep n hn hsq X M hX0 hbest hstep (t + 1), rfl, ?_⟩
  obtain ⟨hv, hab, hk, _⟩ := run_inv n hn hsq X M hX0 hbest hstep t
  obtain ⟨_, h2, _⟩ := hbest t
  obtain ⟨_, h2', _⟩ := hbest (t + 1)
  show |(X (t + 1)).k| ∣ M t + M (t + 1)
  rw [hstep t] at h2' ⊢
  exact (abs_dvd _ _).mpr ((class_shift n (M t) (X t) hv hab hk h2 (M (t + 1))).mp h2')

/-- The first triple (1, a0, |k_1|) is reduced. -/
theorem run_reduced0 (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX0 : X 0 = ⟨1, 0, 1⟩) (hbest : ∀ t, BestIn n (X t) (M t))
    (hstep : ∀ t, X (t + 1) = step n (M t) (X t)) :
    ChakravalaHalting2.Reduced n (|(X 0).k|, M 0, |(X (0 + 1)).k|) := by
  have hs := run_isStep n hn hsq X M hX0 hbest hstep 0
  refine ⟨hs, ?_⟩
  have h : 4 * |(X (0 + 1)).k| ^ 2 + |(X 0).k| ^ 2 ≤ 4 * n := hs.2.2.2.2.2
  have hk0 : |(X 0).k| = 1 := by simp [hX0]
  show 4 * |(X 0).k| ^ 2 + |(X (0 + 1)).k| ^ 2 ≤ 4 * n
  rw [hk0] at h ⊢
  linarith

/-- Halting of Bhaskara's method, for every n > 1 that is neither a square nor a sum of two squares:
some later state has k = 1 or k = -1, and it satisfies a^2 - n b^2 = k. -/
theorem halts_bhaskara (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (h2sq : ∀ a b : ℤ, n ≠ a ^ 2 + b ^ 2) (X : ℕ → State) (M : ℕ → ℤ)
    (hX0 : X 0 = ⟨1, 0, 1⟩) (hbest : ∀ t, BestIn n (X t) (M t))
    (hstep : ∀ t, X (t + 1) = step n (M t) (X t)) :
    ∃ t, 0 < t ∧ ((X t).k = 1 ∨ (X t).k = -1) ∧ (X t).a ^ 2 - n * (X t).b ^ 2 = (X t).k := by
  obtain ⟨t, _, ht⟩ := ChakravalaHalting2.halts_not_sum_two_squares n h2sq
    (fun t => (|(X t).k|, M t, |(X (t + 1)).k|))
    (run_reduced0 n hn hsq X M hX0 hbest hstep)
    (by show |(X 0).k| = 1; simp [hX0])
    (fun t => run_succ n hn hsq X M hX0 hbest hstep t)
  have ht' : |(X (t + 1)).k| = 1 := ht
  exact ⟨t + 1, by omega, (abs_eq zero_le_one).mp ht',
    (run_inv n hn hsq X M hX0 hbest hstep (t + 1)).1⟩

end GanitaPramana.ChakravalaLink

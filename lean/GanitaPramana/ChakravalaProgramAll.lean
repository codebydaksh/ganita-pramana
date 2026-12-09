/-
Module 3, termination, part 7: the program `chakravala` halts with a^2 - n b^2 = 1 for EVERY non-square n > 1.
Author: codebydaksh

Part 5 needed n not a sum of two squares, because then k = -1 cannot occur. Here k = -1 is allowed.
  * `raw_reaches_pm1`: by part 6 (ties allowed), the raw run reaches k = 1 or k = -1.
  * `best1_unique`: the integer nearest sqrt n is the only best choice when |k| = 1
    (n is never exactly halfway between two squares).
  * `periodic`: if the run reaches k = e (e = 1 or -1) at step L, then from there it repeats itself with
    every k multiplied by e: m(L + t) = m(t) and k(L + t + 1) = e * k(t + 1).
  * so if k = -1 at step L, then k = (-1) * (-1) = 1 at step 2L.
  * `chakravala_halts_all`: for some fuel the program stops with k = 1, and then a^2 - n b^2 = 1.
Nontriviality and minimality are established in ChakravalaNontrivial, PellMin and PellFundamental. Added 2026-12-08; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaProgram
import GanitaPramana.ChakravalaHalting3

namespace GanitaPramana.ChakravalaProgramAll
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaChoose GanitaPramana.ChakravalaProgram

/-- With ties allowed (part 6), the raw run reaches k = 1 or k = -1. -/
theorem raw_reaches_pm1 (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ T, 1 ≤ T ∧ ((rawRun n T).k = 1 ∨ (rawRun n T).k = -1) := by
  have hb : ∀ t, BestIn n (rawRun n t) (rawM n t) := fun t => (raw_inv n hn hsq t).2
  obtain ⟨t, _, ht⟩ := ChakravalaHalting3.halts_general n
    (fun t => (|(rawRun n t).k|, rawM n t, |(rawRun n (t + 1)).k|))
    (run_reduced0 n hn hsq (rawRun n) (rawM n) rfl hb (fun t => rawRun_succ n t))
    (by show |(rawRun n 0).k| = 1; simp [rawRun])
    (fun t => run_succ n hn hsq (rawRun n) (rawM n) rfl hb (fun t => rawRun_succ n t) t)
  have ht' : |(rawRun n (t + 1)).k| = 1 := ht
  exact ⟨t + 1, by omega, (abs_eq zero_le_one).mp ht'⟩

/-- The exact step relation k(t+1) * k(t) = m(t)^2 - n. -/
theorem raw_e3 (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (t : ℕ) :
    (rawRun n (t + 1)).k * (rawRun n t).k = rawM n t ^ 2 - n := by
  obtain ⟨⟨hv, hab, _, _⟩, hb⟩ := raw_inv n hn hsq t
  have hbk := coprime_b_k n _ hv hab
  obtain ⟨h3, _⟩ := divides_of_coprime n _ _ _ _ hv hbk hb.2.1
  rw [rawRun_succ]
  exact Int.ediv_mul_cancel h3

theorem rawM_of_ne (n : ℤ) (t : ℕ) (ht : t ≠ 0) : rawM n t = choose n (rawRun n t) := by
  show (if t = 0 then a0 n else choose n (rawRun n t)) = _
  rw [ite_eq_right ht]

/-- A best choice when |k| = 1 is unique: it is the integer nearest sqrt n. -/
theorem best1_unique (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (hbx : ∀ z, 0 < z → |x ^ 2 - n| ≤ |z ^ 2 - n|) (hby : ∀ z, 0 < z → |y ^ 2 - n| ≤ |z ^ 2 - n|) :
    x = y := by
  obtain ⟨hR1, hR2⟩ := isqrt_bounds n (by linarith)
  set R : ℤ := ((isqrt n.toNat : ℕ) : ℤ) with hR
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hRlt : R ^ 2 < n := lt_of_le_of_ne hR1 (hsq R)
  have hRpos : 1 ≤ R := by
    by_contra hc
    push Not at hc
    have : R = 0 := by omega
    rw [this] at hR2
    linarith
  have cand : ∀ w, 0 < w → (∀ z, 0 < z → |w ^ 2 - n| ≤ |z ^ 2 - n|) → w = R ∨ w = R + 1 := by
    intro w hw hbw
    rcases (show w ≤ R - 1 ∨ w = R ∨ w = R + 1 ∨ R + 2 ≤ w by omega) with h | h | h | h
    · exfalso
      have h1 := hbw R (by linarith)
      have hw2 : w ^ 2 < R ^ 2 := by nlinarith
      rw [abs_of_neg (show w ^ 2 - n < 0 by linarith), abs_of_neg (show R ^ 2 - n < 0 by linarith)] at h1
      linarith
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have h1 := hbw (R + 1) (by linarith)
      have hw2 : (R + 1) ^ 2 < w ^ 2 := by nlinarith
      rw [abs_of_pos (show (0 : ℤ) < w ^ 2 - n by linarith),
        abs_of_pos (show (0 : ℤ) < (R + 1) ^ 2 - n by linarith)] at h1
      linarith
  have hxy1 := hbx y hy
  have hxy2 := hby x hx
  rcases cand x hx hbx with h1 | h1 <;> rcases cand y hy hby with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1, h2, abs_of_neg (show R ^ 2 - n < 0 by linarith),
      abs_of_pos (show (0 : ℤ) < (R + 1) ^ 2 - n by linarith)] at hxy1 hxy2
    have h2n : 2 * (n - R ^ 2 - R) = 1 := by linarith
    have h21 : (2 : ℤ) ∣ 1 := ⟨_, h2n.symm⟩
    norm_num at h21
  · exfalso
    rw [h1, h2, abs_of_neg (show R ^ 2 - n < 0 by linarith),
      abs_of_pos (show (0 : ℤ) < (R + 1) ^ 2 - n by linarith)] at hxy1 hxy2
    have h2n : 2 * (n - R ^ 2 - R) = 1 := by linarith
    have h21 : (2 : ℤ) ∣ 1 := ⟨_, h2n.symm⟩
    norm_num at h21
  · rw [h1, h2]

theorem emod_zero_iff (x : ℤ) (K : ℕ) : x % (K : ℤ) = 0 ↔ (K : ℤ) ∣ x :=
  ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

/-- `choose` depends only on |k| and on which m are allowed. -/
theorem choose_congr (n : ℤ) (s s' : State) (hK : s.k.natAbs = s'.k.natAbs)
    (hcls : ∀ m : ℤ, (s.k.natAbs : ℤ) ∣ s.a + s.b * m ↔ (s'.k.natAbs : ℤ) ∣ s'.a + s'.b * m) :
    choose n s = choose n s' := by
  rw [choose_eq, choose_eq]
  have hL : okList s.a s.b s.k.natAbs (isqrt n.toNat) = okList s'.a s'.b s'.k.natAbs (isqrt n.toNat) := by
    unfold okList
    rw [hK]
    congr 1
    funext m
    apply decide_eq_decide.mpr
    refine and_congr Iff.rfl ?_
    rw [emod_zero_iff, emod_zero_iff]
    have h := hcls m
    rw [hK] at h
    exact h
  rw [hL]

/-- From the first time |k| = 1, the run repeats itself with every k multiplied by e. -/
theorem periodic (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (L : ℕ) (hL : 1 ≤ L) (e : ℤ)
    (he : e = 1 ∨ e = -1) (hLk : (rawRun n L).k = e) : ∀ t,
    rawM n (L + t) = rawM n t ∧ (rawRun n (L + t + 1)).k = e * (rawRun n (t + 1)).k := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hb : ∀ t, BestIn n (rawRun n t) (rawM n t) := fun t => (raw_inv n hn hsq t).2
  have hk0 : (rawRun n 0).k = 1 := rfl
  -- k(t+1) = e k(t+1)' from equal choices
  have kstep : ∀ t u, rawM n t = rawM n u → (rawRun n t).k = e * (rawRun n u).k →
      (rawRun n (t + 1)).k = e * (rawRun n (u + 1)).k := by
    intro t u hm hk
    have h1 := raw_e3 n hn hsq t
    have h2 := raw_e3 n hn hsq u
    have hu0 := (raw_inv n hn hsq u).1.2.2.1
    rw [hm, hk] at h1
    have : ((rawRun n (t + 1)).k * e) * (rawRun n u).k = (rawRun n (u + 1)).k * (rawRun n u).k := by
      linear_combination h1 - h2
    have h3 := mul_right_cancel₀ hu0 this
    linear_combination e * h3 - (rawRun n (t + 1)).k * hee
  intro t
  induction t with
  | zero =>
    have hm : rawM n L = rawM n 0 := by
      rw [rawM_of_ne n L (by omega)]
      show choose n (rawRun n L) = a0 n
      have hbL := hb L
      rw [rawM_of_ne n L (by omega)] at hbL
      have hdv : ∀ x : ℤ, (rawRun n L).k ∣ x := by
        intro x
        rw [hLk]
        rcases he with rfl | rfl
        · exact one_dvd _
        · exact (neg_dvd).mpr (one_dvd _)
      have ha := a0_best n hn
      apply best1_unique n hn hsq _ _ hbL.1 ha.1
      · intro z hz; exact hbL.2.2 z hz (hdv _)
      · intro z hz; exact ha.2.2 z hz (one_dvd _)
    refine ⟨hm, ?_⟩
    exact kstep L 0 hm (by rw [hLk, hk0, mul_one])
  | succ t ih =>
    obtain ⟨hm, hk⟩ := ih
    have hk' : (rawRun n (L + (t + 1))).k = e * (rawRun n (t + 1)).k := by
      rw [show L + (t + 1) = L + t + 1 by omega]; exact hk
    have hM : rawM n (L + (t + 1)) = rawM n (t + 1) := by
      rw [rawM_of_ne n (L + (t + 1)) (by omega), rawM_of_ne n (t + 1) (by omega)]
      apply choose_congr
      · rw [hk', Int.natAbs_mul]
        rcases he with rfl | rfl <;> simp
      · intro m
        obtain ⟨⟨hv, hab, hkz, _⟩, hbt⟩ := raw_inv n hn hsq (L + t)
        obtain ⟨⟨hv2, hab2, hkz2, _⟩, hbt2⟩ := raw_inv n hn hsq t
        have c1 := class_shift n _ _ hv hab hkz hbt.2.1 m
        have c2 := class_shift n _ _ hv2 hab2 hkz2 hbt2.2.1 m
        rw [← rawRun_succ n (L + t)] at c1
        rw [← rawRun_succ n t] at c2
        rw [show L + (t + 1) = L + t + 1 by omega, Int.natAbs_dvd, Int.natAbs_dvd, c1, c2, hm]
        have hk1 : (rawRun n (L + t + 1)).k = e * (rawRun n (t + 1)).k := hk
        rw [hk1]
        rcases he with rfl | rfl
        · simp
        · simp [neg_dvd]
    exact ⟨hM, kstep _ _ hM hk'⟩

/-- The raw run reaches k = +1. -/
theorem raw_reaches_plus1 (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ T, 1 ≤ T ∧ (rawRun n T).k = 1 := by
  obtain ⟨L, hL, hLk⟩ := raw_reaches_pm1 n hn hsq
  rcases hLk with h | h
  · exact ⟨L, hL, h⟩
  · refine ⟨L + (L - 1) + 1, by omega, ?_⟩
    have := (periodic n hn hsq L hL (-1) (Or.inr rfl) h (L - 1)).2
    rw [this, show L - 1 + 1 = L by omega, h]
    norm_num

/-- The program halts with a solution of Pell's equation, for every non-square n > 1. -/
theorem chakravala_halts_all (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    ∃ fuel, (chakravala n fuel (startState n)).k = 1 ∧
      (chakravala n fuel (startState n)).a ^ 2 - n * (chakravala n fuel (startState n)).b ^ 2 = 1 := by
  obtain ⟨T, hT0, hTk⟩ := raw_reaches_plus1 n hn hsq
  obtain ⟨j, _, hj, hjk⟩ := chak_track n hn hsq T 1 le_rfl
  have hk1 : (rawRun n j).k = 1 :=
    hjk ⟨T - 1, by omega, by rw [show 1 + (T - 1) = T by omega]; exact hTk⟩
  have hv := (raw_inv n hn hsq j).1.1
  unfold Valid at hv
  refine ⟨T, ?_, ?_⟩
  · rw [← start_eq n hn, hj]; exact hk1
  · rw [← start_eq n hn, hj]
    show ((rawRun n j).a.natAbs : ℤ) ^ 2 - n * ((rawRun n j).b.natAbs : ℤ) ^ 2 = 1
    rw [Int.natAbs_sq, Int.natAbs_sq, hv, hk1]

end GanitaPramana.ChakravalaProgramAll

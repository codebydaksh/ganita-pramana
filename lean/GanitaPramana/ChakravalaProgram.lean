/-
Module 3, termination, part 5: the program `chakravala` in Chakravala.lean halts and is correct.
Author: codebydaksh

`chakravala n fuel (startState n)` runs Bhaskara's method with the computable `choose`, replacing a, b by |a|, |b|
after each step, and stops at k = 1. Proved here, for every n > 1 that is neither a square nor a sum of two squares:
  * `chakravala_halts`: for some fuel it stops with k = 1, and then a^2 - n b^2 = 1.
How: the raw run (no absolute values) from (1, 0, 1) is a best-choice run (parts 3-4), so it reaches
k = 1 or -1 (`halts_bhaskara`). k = -1 is impossible here: a^2 - n b^2 = -1 would make -1 a square mod n,
and then n would be a sum of two squares (Mathlib, `Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`).
Taking |a|, |b| changes nothing: a and b always have the same sign, and `choose` and `step` commute with
changing the sign of both.
The restriction on n is removed in ChakravalaProgramAll; nontriviality, minimality and fundamentality
are established in ChakravalaNontrivial, PellMin and PellFundamental.
Added 2026-12-08; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaChoose
import Mathlib.NumberTheory.SumTwoSquares

namespace GanitaPramana.ChakravalaProgram
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaChoose

/-! ### k = -1 cannot occur when n is not a sum of two squares -/

theorem no_neg_one (n a b : ℤ) (hn : 0 < n) (h2sq : ∀ x y : ℤ, n ≠ x ^ 2 + y ^ 2)
    (h : a ^ 2 - n * b ^ 2 = -1) : False := by
  set N := n.toNat with hNdef
  have hN : (N : ℤ) = n := Int.toNat_of_nonneg hn.le
  have : NeZero N := ⟨by omega⟩
  have hdvd : (N : ℤ) ∣ a ^ 2 + 1 := ⟨b ^ 2, by rw [hN]; linear_combination h⟩
  have hz : ((a ^ 2 + 1 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod N) := ⟨(a : ZMod N), by linear_combination -hz⟩
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
  exact h2sq x y (by rw [← hN]; exact_mod_cast hxy)

/-! ### Changing the sign of a and b -/

def neg (s : State) : State := ⟨-s.a, -s.b, s.k⟩

/-- The state `chakravala` continues with: |a|, |b|, k. -/
def norm (s : State) : State := ⟨(s.a.natAbs : ℤ), (s.b.natAbs : ℤ), s.k⟩

def SameSign (s : State) : Prop := (0 ≤ s.a ∧ 0 ≤ s.b) ∨ (s.a ≤ 0 ∧ s.b ≤ 0)

theorem chak_succ (n : ℤ) (f : ℕ) (s : State) :
    chakravala n (f + 1) s = if s.k = 1 then s else chakravala n f (norm (step n (choose n s) s)) := rfl

theorem norm_neg (s : State) : norm (neg s) = norm s := by
  show (⟨((-s.a).natAbs : ℤ), ((-s.b).natAbs : ℤ), s.k⟩ : State) = ⟨(s.a.natAbs : ℤ), (s.b.natAbs : ℤ), s.k⟩
  rw [Int.natAbs_neg, Int.natAbs_neg]

theorem norm_of_nonneg (s : State) (ha : 0 ≤ s.a) (hb : 0 ≤ s.b) : norm s = s := by
  show (⟨(s.a.natAbs : ℤ), (s.b.natAbs : ℤ), s.k⟩ : State) = s
  rw [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb]

theorem norm_of_nonpos (s : State) (ha : s.a ≤ 0) (hb : s.b ≤ 0) : norm s = neg s := by
  show (⟨(s.a.natAbs : ℤ), (s.b.natAbs : ℤ), s.k⟩ : State) = ⟨-s.a, -s.b, s.k⟩
  rw [Int.ofNat_natAbs_of_nonpos ha, Int.ofNat_natAbs_of_nonpos hb]

theorem okList_neg (a b : ℤ) (K R : ℕ) : okList (-a) (-b) K R = okList a b K R := by
  unfold okList
  congr 1
  funext m
  apply decide_eq_decide.mpr
  have e : -a + -b * m = -(a + b * m) := by ring
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · apply Int.emod_eq_zero_of_dvd
    have := Int.dvd_of_emod_eq_zero h
    rw [e] at this
    exact dvd_neg.mp this
  · apply Int.emod_eq_zero_of_dvd
    rw [e]
    exact dvd_neg.mpr (Int.dvd_of_emod_eq_zero h)

theorem choose_neg (n : ℤ) (s : State) : choose n (neg s) = choose n s := by
  rw [choose_eq, choose_eq]
  show pick (fun m => (m ^ 2 - n).natAbs)
      ((okList (-s.a) (-s.b) s.k.natAbs (isqrt n.toNat)).headD 1)
      (okList (-s.a) (-s.b) s.k.natAbs (isqrt n.toNat)) = _
  rw [okList_neg]

theorem step_neg (n m : ℤ) (s : State) (h1 : s.k ∣ s.a * m + n * s.b) (h2 : s.k ∣ s.a + s.b * m) :
    step n m (neg s) = neg (step n m s) := by
  have e1 : (-s.a * m + n * -s.b) / s.k = -((s.a * m + n * s.b) / s.k) := by
    rw [show -s.a * m + n * -s.b = -(s.a * m + n * s.b) by ring]
    exact Int.neg_ediv_of_dvd h1
  have e2 : (-s.a + -s.b * m) / s.k = -((s.a + s.b * m) / s.k) := by
    rw [show -s.a + -s.b * m = -(s.a + s.b * m) by ring]
    exact Int.neg_ediv_of_dvd h2
  show (⟨(-s.a * m + n * -s.b) / s.k, (-s.a + -s.b * m) / s.k, (m ^ 2 - n) / s.k⟩ : State) =
    ⟨-((s.a * m + n * s.b) / s.k), -((s.a + s.b * m) / s.k), (m ^ 2 - n) / s.k⟩
  rw [e1, e2]

theorem sameSign_step (n m : ℤ) (s : State) (hn : 0 < n) (hm : 0 < m) (hk : s.k ≠ 0)
    (h1 : s.k ∣ s.a * m + n * s.b) (h2 : s.k ∣ s.a + s.b * m) (hs : SameSign s) :
    SameSign (step n m s) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  have ea : (step n m s).a = q1 := by
    show (s.a * m + n * s.b) / s.k = q1
    rw [hq1]
    exact Int.mul_ediv_cancel_left _ hk
  have eb : (step n m s).b = q2 := by
    show (s.a + s.b * m) / s.k = q2
    rw [hq2]
    exact Int.mul_ediv_cancel_left _ hk
  unfold SameSign
  rw [ea, eb]
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hk.lt_or_gt with hk' | hk'
  · right
    constructor
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg ha hm.le, mul_nonneg hn.le hb, mul_neg_of_neg_of_pos hk' hc]
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg hb hm.le, mul_neg_of_neg_of_pos hk' hc]
  · left
    constructor
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg ha hm.le, mul_nonneg hn.le hb, mul_neg_of_pos_of_neg hk' hc]
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg hb hm.le, mul_neg_of_pos_of_neg hk' hc]
  · left
    constructor
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) hm.le, mul_nonneg hn.le (neg_nonneg.mpr hb),
        mul_pos_of_neg_of_neg hk' hc]
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg (neg_nonneg.mpr hb) hm.le, mul_pos_of_neg_of_neg hk' hc]
  · right
    constructor
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) hm.le, mul_nonneg hn.le (neg_nonneg.mpr hb),
        mul_pos hk' hc]
    · by_contra hc; push Not at hc
      nlinarith [mul_nonneg (neg_nonneg.mpr hb) hm.le, mul_pos hk' hc]

/-- One step of `chakravala` from |a|, |b| gives |a'|, |b'| of the raw step. -/
theorem next_norm (n : ℤ) (s : State) (hv : Valid n s) (hab : IsCoprime s.a s.b) (_hk : s.k ≠ 0)
    (hs : SameSign s) (h2 : s.k ∣ s.a + s.b * choose n s) :
    norm (step n (choose n (norm s)) (norm s)) = norm (step n (choose n s) s) := by
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [norm_of_nonneg s ha hb]
  · have hbk := coprime_b_k n s hv hab
    obtain ⟨_, h1⟩ := divides_of_coprime n s.a s.b _ s.k hv hbk h2
    rw [norm_of_nonpos s ha hb, choose_neg, step_neg n _ s h1 h2, norm_neg]

/-! ### The raw run from (1, 0, 1) -/

def a0 (n : ℤ) : ℤ := (startState n).a

def rawRun (n : ℤ) : ℕ → State
  | 0 => ⟨1, 0, 1⟩
  | t + 1 => step n (if t = 0 then a0 n else choose n (rawRun n t)) (rawRun n t)

def rawM (n : ℤ) (t : ℕ) : ℤ := if t = 0 then a0 n else choose n (rawRun n t)

theorem rawRun_succ (n : ℤ) (t : ℕ) : rawRun n (t + 1) = step n (rawM n t) (rawRun n t) := rfl

theorem isqrt_bounds (n : ℤ) (hn : 0 ≤ n) :
    ((isqrt n.toNat : ℕ) : ℤ) ^ 2 ≤ n ∧ n < ((isqrt n.toNat : ℕ) + 1 : ℤ) ^ 2 := by
  constructor
  · have h := Nat.sqrt_le' n.toNat
    have h' : (((isqrt n.toNat) ^ 2 : ℕ) : ℤ) ≤ (n.toNat : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hn] at h'
    exact_mod_cast h'
  · have h := Nat.lt_succ_sqrt' n.toNat
    have h' : (n.toNat : ℤ) < ((((isqrt n.toNat) + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hn] at h'
    exact_mod_cast h'

/-- Bhaskara's start: the integer nearest sqrt n is a best choice at (1, 0, 1). -/
theorem a0_best (n : ℤ) (hn : 1 < n) : BestIn n ⟨1, 0, 1⟩ (a0 n) := by
  obtain ⟨hR1, hR2⟩ := isqrt_bounds n (by linarith)
  set R : ℤ := ((isqrt n.toNat : ℕ) : ℤ) with hR
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hRpos : 1 ≤ R := by
    by_contra hc
    push Not at hc
    have : R = 0 := by omega
    rw [this] at hR2
    linarith
  have ha : a0 n = if n - R ^ 2 ≤ (R + 1) ^ 2 - n then R else R + 1 := rfl
  refine ⟨?_, one_dvd _, ?_⟩
  · rw [ha]; split_ifs <;> linarith
  · intro x hx _
    rcases (show x ≤ R ∨ R + 1 ≤ x by omega) with hxR | hxR
    · have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [mul_le_mul hxR hxR hx.le hR0]
      rw [abs_of_nonpos (show x ^ 2 - n ≤ 0 by linarith), ha]
      split_ifs with hc
      · rw [abs_of_nonpos (show R ^ 2 - n ≤ 0 by linarith)]; linarith
      · rw [abs_of_pos (show (0 : ℤ) < (R + 1) ^ 2 - n by linarith)]; linarith
    · have hx2 : (R + 1) ^ 2 ≤ x ^ 2 := by nlinarith [mul_le_mul hxR hxR (by linarith) hx.le]
      rw [abs_of_pos (show (0 : ℤ) < x ^ 2 - n by linarith), ha]
      split_ifs with hc
      · rw [abs_of_nonpos (show R ^ 2 - n ≤ 0 by linarith)]; linarith
      · rw [abs_of_pos (show (0 : ℤ) < (R + 1) ^ 2 - n by linarith)]; linarith

/-- Invariants of the raw run, and every choice is best. -/
theorem raw_inv (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) : ∀ t,
    (Valid n (rawRun n t) ∧ IsCoprime (rawRun n t).a (rawRun n t).b ∧ (rawRun n t).k ≠ 0 ∧
      SameSign (rawRun n t)) ∧ BestIn n (rawRun n t) (rawM n t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨⟨by simp [rawRun, Valid], (isCoprime_one_left : IsCoprime (1 : ℤ) 0), by simp [rawRun],
      Or.inl ⟨by simp [rawRun], by simp [rawRun]⟩⟩, a0_best n hn⟩
  | succ t ih =>
    obtain ⟨⟨hv, hab, hk, hs⟩, hb⟩ := ih
    obtain ⟨hm, h2, _⟩ := hb
    have hbk := coprime_b_k n _ hv hab
    obtain ⟨h3, h1⟩ := divides_of_coprime n _ _ _ _ hv hbk h2
    have hv' := step_invariant n _ _ hv hk h1 h2 h3
    have hab' := coprime_step n _ _ hv hk h1 h2
    have e3 : (step n (rawM n t) (rawRun n t)).k * (rawRun n t).k = rawM n t ^ 2 - n :=
      Int.ediv_mul_cancel h3
    have hk' : (step n (rawM n t) (rawRun n t)).k ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at e3
      exact hsq (rawM n t) (by linarith)
    have hs' := sameSign_step n _ _ (by linarith) hm hk h1 h2 hs
    rw [rawRun_succ]
    refine ⟨⟨hv', hab', hk', hs'⟩, ?_⟩
    have hM : rawM n (t + 1) = choose n (step n (rawM n t) (rawRun n t)) := by
      show (if t + 1 = 0 then a0 n else choose n (rawRun n (t + 1))) = _
      rw [ite_eq_right (show t + 1 ≠ 0 by omega), rawRun_succ]
    rw [hM]
    exact choose_best n (by linarith) _ hk' (coprime_b_k n _ hv' hab')

/-- The raw run reaches k = 1. -/
theorem raw_reaches_one (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (h2sq : ∀ a b : ℤ, n ≠ a ^ 2 + b ^ 2) : ∃ T, 1 ≤ T ∧ (rawRun n T).k = 1 := by
  obtain ⟨T, hT0, hT1, hTv⟩ := halts_bhaskara n hn hsq h2sq (rawRun n) (rawM n) rfl
    (fun t => (raw_inv n hn hsq t).2) (fun t => rawRun_succ n t)
  refine ⟨T, hT0, ?_⟩
  rcases hT1 with h | h
  · exact h
  · exact (no_neg_one n _ _ (by linarith) h2sq (hTv.trans h)).elim

theorem start_eq (n : ℤ) (hn : 1 < n) : norm (rawRun n 1) = startState n := by
  have ha : 0 < a0 n := (a0_best n hn).1
  show norm (step n (a0 n) ⟨1, 0, 1⟩) = ⟨a0 n, 1, a0 n ^ 2 - n⟩
  simp [norm, step, Int.natAbs_of_nonneg ha.le]

/-- `chakravala`, started from the normalised raw state at time t >= 1, follows the raw run. -/
theorem chak_track (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) : ∀ f t, 1 ≤ t →
    ∃ j, t ≤ j ∧ chakravala n f (norm (rawRun n t)) = norm (rawRun n j) ∧
      ((∃ i < f, (rawRun n (t + i)).k = 1) → (rawRun n j).k = 1) := by
  intro f
  induction f with
  | zero => intro t _; exact ⟨t, le_rfl, rfl, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro t ht
    rw [chak_succ]
    by_cases hk1 : (rawRun n t).k = 1
    · have hk1' : (norm (rawRun n t)).k = 1 := hk1
      rw [ite_eq_left hk1']
      exact ⟨t, le_rfl, rfl, fun _ => hk1⟩
    · have hk1' : ¬ (norm (rawRun n t)).k = 1 := hk1
      rw [ite_eq_right hk1']
      obtain ⟨⟨hv, hab, hk, hs⟩, hb⟩ := raw_inv n hn hsq t
      have hM : rawM n t = choose n (rawRun n t) := by
        show (if t = 0 then a0 n else choose n (rawRun n t)) = _
        rw [ite_eq_right (show t ≠ 0 by omega)]
      have h2 : (rawRun n t).k ∣ (rawRun n t).a + (rawRun n t).b * choose n (rawRun n t) := by
        rw [← hM]; exact hb.2.1
      rw [next_norm n _ hv hab hk hs h2]
      have hX : step n (choose n (rawRun n t)) (rawRun n t) = rawRun n (t + 1) := by
        rw [← hM]; rfl
      rw [hX]
      obtain ⟨j, hj, hj1, hj2⟩ := ih (t + 1) (by omega)
      refine ⟨j, by omega, hj1, fun ⟨i, hi, hik⟩ => hj2 ?_⟩
      rcases i with _ | i
      · exact absurd hik hk1
      · exact ⟨i, by omega, by rw [show t + 1 + i = t + (i + 1) by omega]; exact hik⟩

/-- The program halts with a solution of Pell's equation, for every n > 1 that is neither a square
nor a sum of two squares. -/
theorem chakravala_halts (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (h2sq : ∀ a b : ℤ, n ≠ a ^ 2 + b ^ 2) :
    ∃ fuel, (chakravala n fuel (startState n)).k = 1 ∧
      (chakravala n fuel (startState n)).a ^ 2 - n * (chakravala n fuel (startState n)).b ^ 2 = 1 := by
  obtain ⟨T, hT0, hTk⟩ := raw_reaches_one n hn hsq h2sq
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

end GanitaPramana.ChakravalaProgram

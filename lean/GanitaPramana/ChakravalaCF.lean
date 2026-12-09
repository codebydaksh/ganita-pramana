/-
Track A, step T2: the states of chakravala are the convergents of sqrt n, and no convergent of norm +-1 is skipped.
Author: codebydaksh

Setting. r is any integer with r^2 < n < (r+1)^2. `PellCF.cf n r i` is stage i of the continued fraction of
sqrt n (PellCF.lean): it holds P_i, Q_i and the vector (p1, q1) = (p_{i-1}, q_{i-1}), whose norm is
p1^2 - n q1^2 = (-1)^i Q_i.

`Rep n r s i`: the chakravala state s is stage i up to one sign e = +-1:
  s = (e p1, e q1, (-1)^i Q_i).

Results (all in integers, no square roots):
* `next_rep`: if s is stage i and m is ANY best choice at s (Bhaskara's rule, ties allowed), then either
    m = P_{i+1} and the next state is stage i+1, or
    m = P_{i+1} + Q_i, the next state is stage i+2 (stage i+1 is skipped), and Q_{i+1} >= 2,
  so a skipped stage never has norm +1 or -1. The skip also forces the partial quotient a_{i+1} = 1.
* `raw_visit`: along the raw run, the stage index goes up by 1 or 2 at each step, and every stage j >= 1 with
  Q_j = 1 below the current stage was visited at an earlier time.
* `chakravala_first_cf`: the program stops at (p_{i-1}, q_{i-1}) for the FIRST stage i >= 1 with
  (-1)^i Q_i = 1, i.e. at the first convergent with norm +1.
Together with the classical theorem "the first convergent of norm +1 is the fundamental solution" (step T3) this
gives minimality.

Checked numerically before writing (Python mirror of rawRun, choose and cf): every non-square n <= 3000,
40,471 steps (22,694 of type i+1, 17,777 skips), zero exceptions; the sign rule e_{t+1} = e_t (-1)^i holds.
Added 2026-12-08. Compiled with Lean 4.35.0 / Mathlib v4.35.0 on 2026-12-08 (first build); audit: propext,
Classical.choice, Quot.sound only.
-/
import GanitaPramana.PellCF
import GanitaPramana.ChakravalaProgramAll

namespace GanitaPramana.ChakravalaCF
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaChoose GanitaPramana.ChakravalaProgram GanitaPramana.ChakravalaProgramAll

/-! ### Signs -/

theorem sgn_cases (i : ℕ) : (-1 : ℤ) ^ i = 1 ∨ (-1 : ℤ) ^ i = -1 := by
  induction i with
  | zero => left; exact pow_zero _
  | succ i ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem pm_mul {e c : ℤ} (he : e = 1 ∨ e = -1) (hc : c = 1 ∨ c = -1) : e * c = 1 ∨ e * c = -1 := by
  rcases he with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

theorem pm_sq {c : ℤ} (hc : c = 1 ∨ c = -1) : c ^ 2 = 1 := by
  rcases hc with rfl | rfl <;> norm_num

theorem natAbs_pm (e p : ℤ) (he : e = 1 ∨ e = -1) (hp : 0 ≤ p) : ((e * p).natAbs : ℤ) = p := by
  rcases he with rfl | rfl
  · rw [one_mul]; exact Int.natAbs_of_nonneg hp
  · rw [neg_one_mul, Int.natAbs_neg]; exact Int.natAbs_of_nonneg hp

theorem div_eq_of (X K Y : ℤ) (hK : K ≠ 0) (h : X = K * Y) : X / K = Y := by
  rw [h]; exact Int.mul_ediv_cancel_left Y hK

/-! ### Two more identities of the continued fraction
p_{i-1} = P_i q_{i-1} + Q_i q_{i-2} and n q_{i-1} = P_i p_{i-1} + Q_i p_{i-2}, with two companions needed for the
induction. Like `PellCF.Inv`, they hold for any choice of partial quotients. -/

def J (n : ℤ) (x : PellCF.St) : Prop :=
  x.p1 = x.P * x.q1 + x.Q * x.q2 ∧ n * x.q1 = x.P * x.p1 + x.Q * x.p2 ∧
  x.p2 = x.Q0 * x.q1 - x.P * x.q2 ∧ n * x.q2 = x.Q0 * x.p1 - x.P * x.p2

theorem J_init (n : ℤ) : J n (PellCF.init n) := by
  simp only [J, PellCF.init]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem J_step {n : ℤ} (a : ℤ) {x : PellCF.St} (h : J n x) : J n (PellCF.step a x) := by
  unfold J at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [J, PellCF.step]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a * h1 + h3
  · linear_combination a * h2 + h4
  · linear_combination h1
  · linear_combination h2

theorem J_cf (n r : ℤ) : ∀ j : ℕ, J n (PellCF.cf n r j)
  | 0 => by simp only [PellCF.cf]; exact J_init n
  | j + 1 => by simp only [PellCF.cf]; exact J_step _ (J_cf n r j)

/-! ### Facts about the stages -/

theorem Q_pos (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) : ∀ i : ℕ, 0 < (PellCF.cf n r i).Q
  | 0 => by show (0 : ℤ) < 1; norm_num
  | i + 1 => by
    have h := PellCF.red_cf n r hr1 hr2 i
    unfold PellCF.Red at h
    exact h.1

/-- r < P_{i+1} + Q_i, i.e. P_{i+1} is the largest number below sqrt n in its class mod Q_i. -/
theorem P_next_lt (r P Q : ℤ) (hQ : 0 < Q) : r < (r + P) / Q * Q - P + Q := by
  have hd := PellCF.divmod (r + P) Q
  have ht1 := Int.emod_lt_of_pos (r + P) hQ
  linarith

theorem quot_one (A Q : ℤ) (hQ : 0 < Q) (h1 : Q ≤ A) (h2 : A < 2 * Q) : A / Q = 1 := by
  have hd := PellCF.divmod A Q
  have ht0 := Int.emod_nonneg A hQ.ne'
  have ht1 := Int.emod_lt_of_pos A hQ
  obtain ⟨q, hq⟩ : ∃ q, A / Q = q := ⟨_, rfl⟩
  rw [hq] at hd ⊢
  rcases (show q ≤ 0 ∨ q = 1 ∨ 2 ≤ q by omega) with h | h | h
  · have := mul_le_mul_of_nonneg_left h hQ.le
    linarith
  · exact h
  · have := mul_le_mul_of_nonneg_left h hQ.le
    linarith

theorem cf_nonneg (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (hr0 : 0 ≤ r) : ∀ i : ℕ,
    0 ≤ (PellCF.cf n r i).P ∧ 0 ≤ (PellCF.cf n r i).p1 ∧ 0 ≤ (PellCF.cf n r i).q1 ∧
      0 ≤ (PellCF.cf n r i).p2 ∧ 0 ≤ (PellCF.cf n r i).q2
  | 0 => by
    show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1
    norm_num
  | i + 1 => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := cf_nonneg n r hr1 hr2 hr0 i
    have hQ := Q_pos n r hr1 hr2 i
    have ha : 0 ≤ (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q :=
      Int.ediv_nonneg (by linarith) hQ.le
    have h5 := mul_nonneg ha h1
    have h6 := mul_nonneg ha h2
    refine ⟨(PellCF.P_pos n r hr1 hr2 i).le, ?_, ?_, h1, h2⟩
    · show 0 ≤ (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).p1 + (PellCF.cf n r i).p2
      linarith
    · show 0 ≤ (r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q * (PellCF.cf n r i).q1 + (PellCF.cf n r i).q2
      linarith

/-! ### One step of chakravala from a stage -/

/-- Choosing m = P_{i+1} moves from stage i to stage i+1; the sign e becomes e c. -/
theorem rep_step1 (n a e c : ℤ) (x : PellCF.St) (hQ : 0 < x.Q) (hc : c ^ 2 = 1)
    (hI : PellCF.Inv n x) (hJ : J n x) :
    step n (PellCF.step a x).P ⟨e * x.p1, e * x.q1, c * x.Q⟩ =
      ⟨e * c * (PellCF.step a x).p1, e * c * (PellCF.step a x).q1, -c * (PellCF.step a x).Q⟩ := by
  unfold PellCF.Inv at hI
  unfold J at hJ
  obtain ⟨hA, -, -, -, -⟩ := hI
  obtain ⟨h1, h2, -, -⟩ := hJ
  have hk : c * x.Q ≠ 0 := by
    intro h0
    have h5 : c ^ 2 * x.Q = 0 := by linear_combination c * h0
    rw [hc] at h5
    linarith
  simp only [step, PellCF.step, State.mk.injEq]
  refine ⟨div_eq_of _ _ _ hk ?_, div_eq_of _ _ _ hk ?_, div_eq_of _ _ _ hk ?_⟩
  · linear_combination e * h2 - e * x.Q * (a * x.p1 + x.p2) * hc
  · linear_combination e * h1 - e * x.Q * (a * x.q1 + x.q2) * hc
  · linear_combination hA + x.Q * (x.Q0 + a * (x.P - (a * x.Q - x.P))) * hc

/-- Choosing m = P_{i+1} + Q_i, when the next partial quotient is 1, moves from stage i to stage i+2. -/
theorem rep_step2 (n a e c : ℤ) (x : PellCF.St) (hQ : 0 < x.Q) (hc : c ^ 2 = 1)
    (hI : PellCF.Inv n x) (hJ : J n x) :
    step n ((PellCF.step a x).P + x.Q) ⟨e * x.p1, e * x.q1, c * x.Q⟩ =
      ⟨e * c * (PellCF.step 1 (PellCF.step a x)).p1, e * c * (PellCF.step 1 (PellCF.step a x)).q1,
        c * (PellCF.step 1 (PellCF.step a x)).Q⟩ := by
  unfold PellCF.Inv at hI
  unfold J at hJ
  obtain ⟨hA, -, -, -, -⟩ := hI
  obtain ⟨h1, h2, -, -⟩ := hJ
  have hk : c * x.Q ≠ 0 := by
    intro h0
    have h5 : c ^ 2 * x.Q = 0 := by linear_combination c * h0
    rw [hc] at h5
    linarith
  simp only [step, PellCF.step, State.mk.injEq]
  refine ⟨div_eq_of _ _ _ hk ?_, div_eq_of _ _ _ hk ?_, div_eq_of _ _ _ hk ?_⟩
  · linear_combination e * h2 - e * x.Q * (a * x.p1 + x.p2 + x.p1) * hc
  · linear_combination e * h1 - e * x.Q * (a * x.q1 + x.q2 + x.q1) * hc
  · linear_combination hA - x.Q * (x.Q + 2 * (a * x.Q - x.P) - (x.Q0 + a * (x.P - (a * x.Q - x.P)))) * hc

/-! ### A best choice at a stage is P_{i+1} or P_{i+1} + Q_i -/

theorem best_cases (n r a e c m : ℤ) (x : PellCF.St)
    (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (hQ : 0 < x.Q) (hc : c ^ 2 = 1)
    (hI : PellCF.Inv n x) (hJ : J n x)
    (hP1 : 0 < a * x.Q - x.P) (hP2 : a * x.Q - x.P ≤ r) (hP3 : r < a * x.Q - x.P + x.Q)
    (hbk : IsCoprime (e * x.q1) (c * x.Q))
    (hb : BestIn n ⟨e * x.p1, e * x.q1, c * x.Q⟩ m) :
    m = a * x.Q - x.P ∨
      (m = a * x.Q - x.P + x.Q ∧
        2 * (a * x.Q - x.P) + x.Q ≤ 2 * (x.Q0 + a * (x.P - (a * x.Q - x.P)))) := by
  unfold PellCF.Inv at hI
  unfold J at hJ
  obtain ⟨hA, -, -, -, -⟩ := hI
  obtain ⟨h1, -, -, -⟩ := hJ
  obtain ⟨hm, h2, hmin⟩ := hb
  -- the two candidates are in the allowed class
  have hk1 : c * x.Q ∣ e * x.p1 + e * x.q1 * (a * x.Q - x.P) :=
    ⟨c * e * (a * x.q1 + x.q2), by linear_combination e * h1 - e * x.Q * (a * x.q1 + x.q2) * hc⟩
  have hk2 : c * x.Q ∣ e * x.p1 + e * x.q1 * (a * x.Q - x.P + x.Q) :=
    ⟨c * e * (a * x.q1 + x.q2 + x.q1),
      by linear_combination e * h1 - e * x.Q * (a * x.q1 + x.q2 + x.q1) * hc⟩
  have hdiv : c * x.Q ∣ (a * x.Q - x.P) - m :=
    (class_iff m ⟨e * x.p1, e * x.q1, c * x.Q⟩ hbk h2 (a * x.Q - x.P)).mp hk1
  have hb1 := hmin (a * x.Q - x.P) hP1 hk1
  have hb2 := hmin (a * x.Q - x.P + x.Q) (by linarith) hk2
  obtain ⟨P', hP'⟩ : ∃ P', P' = a * x.Q - x.P := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = x.Q0 + a * (x.P - P') := ⟨_, rfl⟩
  rw [← hP'] at hP1 hP2 hP3 hdiv hb1 hb2 ⊢
  rw [← hQ']
  have hprod : P' ^ 2 + x.Q * Q' = n := by rw [hQ', hP']; linear_combination hA
  obtain ⟨w, hw⟩ := dvd_trans (dvd_mul_left x.Q c) hdiv
  have hr0 : 0 ≤ r := by linarith
  have hP'sq : P' ^ 2 < n := by nlinarith [mul_le_mul hP2 hP2 hP1.le hr0]
  have hU : (r + 1) ^ 2 ≤ (P' + x.Q) ^ 2 := by
    have hle : r + 1 ≤ P' + x.Q := by linarith
    nlinarith [mul_le_mul hle hle (by linarith) (by linarith)]
  rcases (show 1 ≤ w ∨ w = 0 ∨ w = -1 ∨ w ≤ -2 by omega) with hw1 | hw0 | hwm | hw2
  · -- m <= P' - Q_i: further below sqrt n than P'
    exfalso
    have := mul_le_mul_of_nonneg_left hw1 hQ.le
    have hmlt : m < P' := by linarith
    have hsq' : m ^ 2 < P' ^ 2 := by
      nlinarith [mul_pos hm (sub_pos.mpr hmlt), mul_pos (sub_pos.mpr hmlt) (sub_pos.mpr hmlt)]
    rw [abs_of_neg (show m ^ 2 - n < 0 by linarith), abs_of_neg (show P' ^ 2 - n < 0 by linarith)] at hb1
    linarith
  · left
    subst hw0
    linear_combination -hw
  · right
    have hmeq : m = P' + x.Q := by subst hwm; linear_combination -hw
    refine ⟨hmeq, ?_⟩
    rw [hmeq] at hb1
    rw [abs_of_pos (show (0 : ℤ) < (P' + x.Q) ^ 2 - n by linarith),
      abs_of_neg (show P' ^ 2 - n < 0 by linarith)] at hb1
    by_contra hcon
    push Not at hcon
    have h3 : 2 * Q' + 1 ≤ 2 * P' + x.Q := by omega
    have := mul_le_mul_of_nonneg_left h3 hQ.le
    linarith
  · -- m >= P' + 2 Q_i: further above sqrt n than P' + Q_i
    exfalso
    have := mul_le_mul_of_nonneg_left hw2 hQ.le
    have hmgt : P' + x.Q < m := by linarith
    have hU0 : 0 < P' + x.Q := by linarith
    have hsq' : (P' + x.Q) ^ 2 < m ^ 2 := by
      nlinarith [mul_pos hU0 (sub_pos.mpr hmgt), mul_pos (sub_pos.mpr hmgt) (sub_pos.mpr hmgt)]
    rw [abs_of_pos (show (0 : ℤ) < m ^ 2 - n by linarith),
      abs_of_pos (show (0 : ℤ) < (P' + x.Q) ^ 2 - n by linarith)] at hb2
    linarith

/-! ### Stages along the run -/

/-- The chakravala state s is stage i, up to a sign e = +-1. -/
def Rep (n r : ℤ) (s : State) (i : ℕ) : Prop :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    s = ⟨e * (PellCF.cf n r i).p1, e * (PellCF.cf n r i).q1, (-1) ^ i * (PellCF.cf n r i).Q⟩

theorem rep_k {n r : ℤ} {s : State} {i : ℕ} (h : Rep n r s i) : s.k = (-1) ^ i * (PellCF.cf n r i).Q := by
  obtain ⟨e, -, hs⟩ := h
  subst hs
  rfl

/-- From stage i, any best choice leads to stage i+1, or to stage i+2 skipping a stage with Q >= 2. -/
theorem next_rep (n r : ℤ) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) (s : State) (m : ℤ)
    (hrep : Rep n r s i) (hbk : IsCoprime s.b s.k) (hb : BestIn n s m) :
    Rep n r (step n m s) (i + 1) ∨
      (Rep n r (step n m s) (i + 2) ∧ 2 ≤ (PellCF.cf n r (i + 1)).Q) := by
  obtain ⟨e, he, hs⟩ := hrep
  subst hs
  have hc := sgn_cases i
  have hc2 := pm_sq hc
  have hQ := Q_pos n r hr1 hr2 i
  have hI := PellCF.inv_cf n r i
  have hJ := J_cf n r i
  have hred := PellCF.red_cf n r hr1 hr2 i
  unfold PellCF.Red at hred
  obtain ⟨hQ1, hP2, -, hQ1u⟩ := hred
  have hP1 := PellCF.P_pos n r hr1 hr2 i
  have hP3 := P_next_lt r (PellCF.cf n r i).P (PellCF.cf n r i).Q hQ
  rcases best_cases n r ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q) e ((-1) ^ i) m
      (PellCF.cf n r i) hr1 hr2 hQ hc2 hI hJ hP1 hP2 hP3 hbk hb with hm | ⟨hm, hineq⟩
  · left
    refine ⟨e * (-1) ^ i, pm_mul he hc, ?_⟩
    have key := rep_step1 n ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q) e ((-1) ^ i)
      (PellCF.cf n r i) hQ hc2 hI hJ
    have hpow : (-1 : ℤ) ^ (i + 1) = -(-1) ^ i := by rw [pow_succ]; ring
    rw [hm, hpow]
    exact key
  · right
    -- the skip forces the next partial quotient to be 1, and Q_{i+1} >= 2
    have hQ2 : 2 ≤ (PellCF.cf n r (i + 1)).Q := by
      by_contra hcon
      have h1 : (PellCF.cf n r (i + 1)).Q = 1 := by omega
      have h2 : 2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q ≤ 2 * (PellCF.cf n r (i + 1)).Q :=
        hineq
      omega
    have hq1 : (r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q = 1 := by
      have h2 : 2 * (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q ≤ 2 * (PellCF.cf n r (i + 1)).Q :=
        hineq
      have h3 : r < (PellCF.cf n r (i + 1)).P + (PellCF.cf n r i).Q := hP3
      exact quot_one _ _ hQ1 hQ1u (by omega)
    have hcf2 : PellCF.cf n r (i + 2) = PellCF.step 1 (PellCF.cf n r (i + 1)) := by
      show PellCF.step ((r + (PellCF.cf n r (i + 1)).P) / (PellCF.cf n r (i + 1)).Q) (PellCF.cf n r (i + 1)) = _
      rw [hq1]
    refine ⟨⟨e * (-1) ^ i, pm_mul he hc, ?_⟩, hQ2⟩
    have key := rep_step2 n ((r + (PellCF.cf n r i).P) / (PellCF.cf n r i).Q) e ((-1) ^ i)
      (PellCF.cf n r i) hQ hc2 hI hJ
    have hpow : (-1 : ℤ) ^ (i + 2) = (-1) ^ i := by rw [pow_add]; norm_num
    rw [hm, hpow, hcf2]
    exact key

/-- Along the raw run: the stage index i satisfies t <= i, and every stage j with 1 <= j < i and Q_j = 1 was
visited at some time u with 1 <= u < t. -/
theorem raw_visit (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (hr1 : r ^ 2 < n)
    (hr2 : n < (r + 1) ^ 2) : ∀ t : ℕ, ∃ i : ℕ, Rep n r (rawRun n t) i ∧ t ≤ i ∧ (1 ≤ i → 1 ≤ t) ∧
      ∀ j : ℕ, 1 ≤ j → j < i → (PellCF.cf n r j).Q = 1 →
        ∃ u, 1 ≤ u ∧ u < t ∧ Rep n r (rawRun n u) j := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, ⟨1, Or.inl rfl, ?_⟩, le_rfl, fun h => h,
      fun j hj1 hj2 _ => absurd hj2 (by omega)⟩
    show (⟨1, 0, 1⟩ : State) = ⟨1 * 1, 1 * 0, (-1) ^ 0 * 1⟩
    norm_num
  | succ t ih =>
    obtain ⟨i, hrep, hti, hpos, hvis⟩ := ih
    obtain ⟨⟨hv, hab, -, -⟩, hb⟩ := raw_inv n hn hsq t
    have hbk := coprime_b_k n _ hv hab
    rcases next_rep n r hr1 hr2 i (rawRun n t) (rawM n t) hrep hbk hb with h1 | ⟨h2, hQ2⟩
    · refine ⟨i + 1, by rw [rawRun_succ]; exact h1, by omega, fun _ => by omega, ?_⟩
      intro j hj1 hj2 hjQ
      rcases (show j < i ∨ j = i by omega) with hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hj1 hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · subst hji
        exact ⟨t, hpos hj1, by omega, hrep⟩
    · refine ⟨i + 2, by rw [rawRun_succ]; exact h2, by omega, fun _ => by omega, ?_⟩
      intro j hj1 hj2 hjQ
      rcases (show j < i ∨ j = i ∨ j = i + 1 by omega) with hji | hji | hji
      · obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hj1 hji hjQ
        exact ⟨u, hu1, by omega, hu3⟩
      · subst hji
        exact ⟨t, hpos hj1, by omega, hrep⟩
      · subst hji
        exact absurd hjQ (by omega)

/-! ### The program stops at the first convergent of norm +1 -/

/-- From time t on, the program follows the raw run and stops exactly at the first k = 1. -/
theorem chak_first (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (T : ℕ) (hT : (rawRun n T).k = 1)
    (hmin : ∀ u, 1 ≤ u → u < T → (rawRun n u).k ≠ 1) :
    ∀ f t, 1 ≤ t → t ≤ T → T - t < f →
      chakravala n f (ChakravalaProgram.norm (rawRun n t)) = ChakravalaProgram.norm (rawRun n T) := by
  intro f
  induction f with
  | zero => intro t _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro t ht1 htT hf
    rw [chak_succ]
    by_cases hk1 : (rawRun n t).k = 1
    · have hk1' : (ChakravalaProgram.norm (rawRun n t)).k = 1 := hk1
      rw [ite_eq_left hk1']
      have htT' : t = T := by
        by_contra hne
        exact hmin t ht1 (by omega) hk1
      rw [htT']
    · have hk1' : ¬ (ChakravalaProgram.norm (rawRun n t)).k = 1 := hk1
      rw [ite_eq_right hk1']
      have htT' : t < T := by
        rcases (show t < T ∨ t = T by omega) with h | h
        · exact h
        · exfalso; apply hk1; rw [h]; exact hT
      obtain ⟨⟨hv, hab, hk, hs⟩, hb⟩ := raw_inv n hn hsq t
      have hM : rawM n t = choose n (rawRun n t) := rawM_of_ne n t (by omega)
      have h2 : (rawRun n t).k ∣ (rawRun n t).a + (rawRun n t).b * choose n (rawRun n t) := by
        rw [← hM]; exact hb.2.1
      rw [next_norm n _ hv hab hk hs h2]
      have hX : step n (choose n (rawRun n t)) (rawRun n t) = rawRun n (t + 1) := by
        rw [← hM]; rfl
      rw [hX]
      exact ih (t + 1) (by omega) (by omega) (by omega)

/-- T2. For every non-square n > 1 (r = floor sqrt n), the program stops at (p_{i-1}, q_{i-1}) where i is the
first stage i >= 1 whose convergent has norm (-1)^i Q_i = +1. -/
theorem chakravala_first_cf (n r : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n)
    (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) :
    ∃ fuel i, 1 ≤ i ∧
      chakravala n fuel (startState n) = ⟨(PellCF.cf n r i).p1, (PellCF.cf n r i).q1, 1⟩ ∧
      (-1) ^ i * (PellCF.cf n r i).Q = 1 ∧
      ∀ j, 1 ≤ j → j < i → (-1) ^ j * (PellCF.cf n r j).Q ≠ 1 := by
  classical
  have hex := raw_reaches_plus1 n hn hsq
  obtain ⟨hT1, hT2⟩ := Nat.find_spec hex
  have hTmin : ∀ u, 1 ≤ u → u < Nat.find hex → (rawRun n u).k ≠ 1 :=
    fun u hu1 hu hk => Nat.find_min hex hu ⟨hu1, hk⟩
  obtain ⟨i, hrep, hti, -, hvis⟩ := raw_visit n r hn hsq hr1 hr2 (Nat.find hex)
  have hr0 : 0 ≤ r := by linarith
  have hk := rep_k hrep
  rw [hT2] at hk
  refine ⟨Nat.find hex, i, by omega, ?_, hk.symm, ?_⟩
  · rw [← start_eq n hn, chak_first n hn hsq (Nat.find hex) hT2 hTmin (Nat.find hex) 1 le_rfl hT1
      (by omega)]
    obtain ⟨e, he, hs⟩ := hrep
    obtain ⟨-, hp, hq, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 i
    rw [hs]
    show (⟨((e * (PellCF.cf n r i).p1).natAbs : ℤ), ((e * (PellCF.cf n r i).q1).natAbs : ℤ),
      (-1) ^ i * (PellCF.cf n r i).Q⟩ : State) = ⟨(PellCF.cf n r i).p1, (PellCF.cf n r i).q1, 1⟩
    rw [natAbs_pm e _ he hp, natAbs_pm e _ he hq, ← hk]
  · intro j hj1 hj2 hjk
    have hQj := Q_pos n r hr1 hr2 j
    have hQ1 : (PellCF.cf n r j).Q = 1 := by
      rcases sgn_cases j with h | h
      · rw [h, one_mul] at hjk; exact hjk
      · rw [h] at hjk; exfalso; linarith
    obtain ⟨u, hu1, hu2, hu3⟩ := hvis j hj1 hj2 hQ1
    exact hTmin u hu1 hu2 (by rw [rep_k hu3]; exact hjk)

end GanitaPramana.ChakravalaCF

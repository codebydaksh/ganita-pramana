/-
Option 1B, completion: universal reachability for Bhaskara's n = 61 and the exact small cases n = 5, 13, 21.
Author: codebydaksh

Candidate extension. Imports ChakravalaOddFour; changes no existing module.

For every admissible run (any tie-breaking; here every best choice is in fact forced):
* `bhaskara61_all` (n = 61): the states at times 1, 2 are (8, 1, 3) and (39, 5, -4); the cube rule followed by
  squaring at time 2 gives (1766319049, 226153980), the fundamental solution (Vija-ganita 87, Colebrooke p. 178).
* `small21` (n = 21): the state at time 1 is (5, 1, 4), whose cube (55, 12) is the fundamental solution.
* `small13` (n = 13): the first states are (4, 1, 3), (7, 2, -3), (-18, -5, -1); squaring gives (649, 180).
* `small5`  (n = 5):  the state at time 1 is (2, 1, -1); squaring gives (9, 4).
* `odd4_mod8`: odd A, B with A^2 - n B^2 = +-4 force n = 5 mod 8, so for n <= 25 an odd norm-4 state needs
  n in {5, 13, 21} (`small_list`).
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaOddFour

namespace GanitaPramana.ChakravalaSmall
open GanitaPramana.Chakravala GanitaPramana.ChakravalaLink GanitaPramana.ChakravalaRuns
  GanitaPramana.ChakravalaShortcut GanitaPramana.ChakravalaOddFour

/-! ### Forced choices -/

theorem choice_bound (n : ℤ) (s : State) (m x c : ℤ) (hb : BestIn n s m) (hx : 0 < x)
    (hdx : s.k ∣ s.a + s.b * x) (hc : |x ^ 2 - n| = c) : 0 < m ∧ -c ≤ m ^ 2 - n ∧ m ^ 2 - n ≤ c := by
  have h := hb.2.2 x hx hdx
  rw [hc] at h
  exact ⟨hb.1, (abs_le.mp h).1, (abs_le.mp h).2⟩

/-- Pin a positive integer between two squares, without nonlinear search. -/
theorem sq_pin (m p q : ℤ) (hm : 0 < m) (hp : 0 ≤ p) (hq : 0 ≤ q) (hlo : p ^ 2 < m ^ 2)
    (hhi : m ^ 2 < (q + 1) ^ 2) : p < m ∧ m ≤ q := by
  constructor
  · by_contra h
    have h' := not_lt.mp h
    have hmm := mul_le_mul h' h' hm.le hp
    have e1 := sq m
    have e2 := sq p
    linarith
  · by_contra h
    have h' : q + 1 ≤ m := by omega
    have hmm := mul_le_mul h' h' (by linarith) hm.le
    have e1 := sq m
    have e2 := sq (q + 1)
    linarith

theorem odd4_mod8 (a b n : ℤ)
    (h : (2 * a + 1) ^ 2 - n * (2 * b + 1) ^ 2 = 4 ∨ (2 * a + 1) ^ 2 - n * (2 * b + 1) ^ 2 = -4) :
    n % 8 = 5 := by
  obtain ⟨w, hw⟩ := Int.even_mul_succ_self a
  obtain ⟨w', hw'⟩ := Int.even_mul_succ_self b
  have e1 : (2 * a + 1) ^ 2 = 8 * w + 1 := by linear_combination 4 * hw
  have e2 : (2 * b + 1) ^ 2 = 8 * w' + 1 := by linear_combination 4 * hw'
  rcases h with h | h
  · have h3 : n + 8 * (n * w') = 8 * w - 3 := by linear_combination -h + e1 - n * e2
    generalize n * w' = z at h3
    omega
  · have h3 : n + 8 * (n * w') = 8 * w + 5 := by linear_combination -h + e1 - n * e2
    generalize n * w' = z at h3
    omega

theorem small_list (n : ℤ) (h8 : n % 8 = 5) (h1 : 1 < n) (h25 : n ≤ 25) : n = 5 ∨ n = 13 ∨ n = 21 := by
  omega

/-! ### n = 61 -/

theorem not_sq61 : ∀ x : ℤ, x ^ 2 ≠ 61 := not_sq_61

theorem reach61 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 61 X M) :
    X 1 = ⟨8, 1, 3⟩ ∧ X 2 = ⟨39, 5, -4⟩ := by
  obtain ⟨hX0, hb, hs⟩ := hX
  have hm0 : M 0 = 8 := by
    obtain ⟨hp, h1, h2⟩ := choice_bound 61 ⟨1, 0, 1⟩ (M 0) 8 3 (hX0 ▸ hb 0) (by norm_num) ⟨1, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 0) 7 8 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    omega
  have hx1 : X 1 = ⟨8, 1, 3⟩ :=
    (hs 0).trans (by rw [hX0, hm0] <;> first | rfl | decide)
  have hm1 : M 1 = 7 := by
    have hb1 := hx1 ▸ hb 1
    obtain ⟨hp, h1, h2⟩ := choice_bound 61 ⟨8, 1, 3⟩ (M 1) 7 12 hb1 (by norm_num) ⟨5, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 1) 6 8 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := hb1.2.1
    dsimp only at hc
    omega
  exact ⟨hx1, (hs 1).trans (by rw [hx1, hm1] <;> first | rfl | decide)⟩

/-- Bhaskara's example, for every admissible run: the first states, and the fundamental solution produced by the
cube rule and squaring at the state (39, 5, -4). -/
theorem bhaskara61_all (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 61 X M) :
    X 1 = ⟨8, 1, 3⟩ ∧ X 2 = ⟨39, 5, -4⟩ ∧
      ∃ h : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk 1766319049 226153980 h) := by
  obtain ⟨h1, h2⟩ := reach61 X M hX
  refine ⟨h1, h2, bhaskara61 X M hX ?_ ?_ ?_ ?_⟩
  · rw [h1]; exact ⟨by decide, by decide, by decide⟩
  · rw [h2] <;> rfl
  · rw [h2] <;> rfl
  · rw [h2] <;> rfl

/-! ### n = 21 -/

theorem not_sq21 : ∀ x : ℤ, x ^ 2 ≠ 21 := by
  intro x hx
  rcases (show x ≤ -5 ∨ (-4 ≤ x ∧ x ≤ 4) ∨ 5 ≤ x by omega) with h | ⟨h1, h2⟩ | h <;> nlinarith

theorem reach21 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 21 X M) :
    X 1 = ⟨5, 1, 4⟩ ∧ X 2 = ⟨9, 2, -3⟩ ∧ X 3 = ⟨-23, -5, 4⟩ ∧ X 4 = ⟨-55, -12, 1⟩ := by
  obtain ⟨hX0, hb, hs⟩ := hX
  have hm0 : M 0 = 5 := by
    obtain ⟨hp, h1, h2⟩ := choice_bound 21 ⟨1, 0, 1⟩ (M 0) 5 4 (hX0 ▸ hb 0) (by norm_num) ⟨1, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 0) 4 5 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    omega
  have hx1 : X 1 = ⟨5, 1, 4⟩ :=
    (hs 0).trans (by rw [hX0, hm0] <;> first | rfl | decide)
  have hm1 : M 1 = 3 := by
    have hb1 := hx1 ▸ hb 1
    obtain ⟨hp, h1, h2⟩ := choice_bound 21 ⟨5, 1, 4⟩ (M 1) 3 12 hb1 (by norm_num) ⟨2, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 1) 2 5 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := hb1.2.1
    dsimp only at hc
    omega
  have hx2 : X 2 = ⟨9, 2, -3⟩ :=
    (hs 1).trans (by rw [hx1, hm1] <;> first | rfl | decide)
  have hm2 : M 2 = 3 := by
    have hb2 := hx2 ▸ hb 2
    obtain ⟨hp, h1, h2⟩ := choice_bound 21 ⟨9, 2, -3⟩ (M 2) 3 12 hb2 (by norm_num) ⟨-5, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 2) 2 5 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := hb2.2.1
    dsimp only at hc
    omega
  have hx3 : X 3 = ⟨-23, -5, 4⟩ :=
    (hs 2).trans (by rw [hx2, hm2] <;> first | rfl | decide)
  have hm3 : M 3 = 5 := by
    obtain ⟨hp, h1, h2⟩ := choice_bound 21 ⟨-23, -5, 4⟩ (M 3) 5 4 (hx3 ▸ hb 3) (by norm_num) ⟨-12, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 3) 4 5 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    omega
  exact ⟨hx1, hx2, hx3, (hs 3).trans (by rw [hx3, hm3] <;> first | rfl | decide)⟩

/-- n = 21: the first state with k in {+-1, +-2, +-4} is (5, 1, 4) at time 1, and the cube rule (the formula of
`shortcut_odd4_plus` with a = 2, b = 0) gives (55, 12), the fundamental solution. -/
theorem small21 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 21 X M) :
    X 1 = ⟨5, 1, 4⟩ ∧
      ((2 * 2 + 1) * (2 * 2 ^ 2 + 2 * 2 - 1) = (55 : ℤ) ∧ (2 * 0 + 1) * (2 * 2 ^ 2 + 2 * 2) = (12 : ℤ)) ∧
      ∃ h : (55 : ℤ) ^ 2 - 21 * 12 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk 55 12 h) := by
  obtain ⟨h1, h2, h3, h4⟩ := reach21 X M hX
  refine ⟨h1, ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨T, hT1, hTk, hmin, h, hf⟩ := run_fundamental 21 (by norm_num) not_sq21 X M hX
  have hT : T = 4 := by
    rcases (show T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ 5 ≤ T by omega) with h' | h' | h' | h' | h'
    · subst h'; rw [h1] at hTk; exact absurd hTk (by decide)
    · subst h'; rw [h2] at hTk; exact absurd hTk (by decide)
    · subst h'; rw [h3] at hTk; exact absurd hTk (by decide)
    · exact h'
    · exact absurd (show (X 4).k = 1 by rw [h4] <;> rfl) (hmin 4 (by norm_num) (by omega))
  subst hT
  have h' : (55 : ℤ) ^ 2 - 21 * 12 ^ 2 = 1 := by norm_num
  exact ⟨h', isFund_congr h h' (by rw [h4] <;> rfl) (by rw [h4] <;> rfl) hf⟩

/-! ### n = 13 -/

theorem not_sq13 : ∀ x : ℤ, x ^ 2 ≠ 13 := by
  intro x hx
  rcases (show x ≤ -4 ∨ (-3 ≤ x ∧ x ≤ 3) ∨ 4 ≤ x by omega) with h | ⟨h1, h2⟩ | h <;> nlinarith

theorem reach13 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 13 X M) :
    X 1 = ⟨4, 1, 3⟩ ∧ X 2 = ⟨7, 2, -3⟩ ∧ X 3 = ⟨-18, -5, -1⟩ := by
  obtain ⟨hX0, hb, hs⟩ := hX
  have hm0 : M 0 = 4 := by
    obtain ⟨hp, h1, h2⟩ := choice_bound 13 ⟨1, 0, 1⟩ (M 0) 4 3 (hX0 ▸ hb 0) (by norm_num) ⟨1, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 0) 3 4 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    omega
  have hx1 : X 1 = ⟨4, 1, 3⟩ :=
    (hs 0).trans (by rw [hX0, hm0] <;> first | rfl | decide)
  have hm1 : M 1 = 2 := by
    have hb1 := hx1 ▸ hb 1
    obtain ⟨hp, h1, h2⟩ := choice_bound 13 ⟨4, 1, 3⟩ (M 1) 2 9 hb1 (by norm_num) ⟨2, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 1) 1 4 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := hb1.2.1
    dsimp only at hc
    omega
  have hx2 : X 2 = ⟨7, 2, -3⟩ :=
    (hs 1).trans (by rw [hx1, hm1] <;> first | rfl | decide)
  have hm2 : M 2 = 4 := by
    obtain ⟨hp, h1, h2⟩ := choice_bound 13 ⟨7, 2, -3⟩ (M 2) 4 3 (hx2 ▸ hb 2) (by norm_num) ⟨-5, rfl⟩
      (by first | decide | norm_num)
    obtain ⟨u2, u1⟩ := sq_pin (M 2) 3 4 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
    omega
  exact ⟨hx1, hx2, (hs 2).trans (by rw [hx2, hm2] <;> first | rfl | decide)⟩

/-- n = 13: the first state with k in {+-1, +-2, +-4} is (-18, -5, -1) at time 3 (the norm-4 convergent 3/1 is
skipped); squaring gives (649, 180), the fundamental solution. -/
theorem small13 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 13 X M) :
    (X 1).k = 3 ∧ (X 2).k = -3 ∧ X 3 = ⟨-18, -5, -1⟩ ∧
      ∃ h : (649 : ℤ) ^ 2 - 13 * 180 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk 649 180 h) := by
  obtain ⟨h1, h2, h3⟩ := reach13 X M hX
  refine ⟨by rw [h1] <;> rfl, by rw [h2] <;> rfl, h3, ?_⟩
  have hbefore : ∀ v, 1 ≤ v → v ≤ 3 → (X v).k ≠ 1 := by
    intro v hv1 hv3
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with hv | hv | hv <;> subst hv
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  obtain ⟨h, hf⟩ := shortcut_neg_one 13 (by norm_num) not_sq13 X M hX 3 (by norm_num) hbefore
    (by rw [h3] <;> rfl)
  have h' : (649 : ℤ) ^ 2 - 13 * 180 ^ 2 = 1 := by norm_num
  exact ⟨h', isFund_congr h h' (by rw [h3] <;> first | rfl | decide) (by rw [h3] <;> first | rfl | decide) hf⟩

/-! ### n = 5 -/

theorem not_sq5 : ∀ x : ℤ, x ^ 2 ≠ 5 := by
  intro x hx
  rcases (show x ≤ -3 ∨ (-2 ≤ x ∧ x ≤ 2) ∨ 3 ≤ x by omega) with h | ⟨h1, h2⟩ | h <;> nlinarith

/-- n = 5: the state at time 1 is (2, 1, -1); squaring gives (9, 4), the fundamental solution. -/
theorem small5 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 5 X M) :
    X 1 = ⟨2, 1, -1⟩ ∧
      ∃ h : (9 : ℤ) ^ 2 - 5 * 4 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk 9 4 h) := by
  have hx1 : X 1 = ⟨2, 1, -1⟩ := by
    obtain ⟨hX0, hb, hs⟩ := hX
    have hm0 : M 0 = 2 := by
      obtain ⟨hp, h1, h2⟩ := choice_bound 5 ⟨1, 0, 1⟩ (M 0) 2 1 (hX0 ▸ hb 0) (by norm_num) ⟨1, rfl⟩
        (by first | decide | norm_num)
      obtain ⟨u2, u1⟩ := sq_pin (M 0) 1 2 hp (by norm_num) (by norm_num) (by linarith) (by linarith)
      omega
    exact (hs 0).trans (by rw [hX0, hm0] <;> first | rfl | decide)
  refine ⟨hx1, ?_⟩
  have hbefore : ∀ v, 1 ≤ v → v ≤ 1 → (X v).k ≠ 1 := by
    intro v hv1 hv2
    have hv : v = 1 := by omega
    subst hv
    rw [hx1]; decide
  obtain ⟨h, hf⟩ := shortcut_neg_one 5 (by norm_num) not_sq5 X M hX 1 (by norm_num) hbefore (by rw [hx1] <;> rfl)
  have h' : (9 : ℤ) ^ 2 - 5 * 4 ^ 2 = 1 := by norm_num
  exact ⟨h', isFund_congr h h' (by rw [hx1] <;> first | rfl | decide) (by rw [hx1] <;> first | rfl | decide) hf⟩

end GanitaPramana.ChakravalaSmall

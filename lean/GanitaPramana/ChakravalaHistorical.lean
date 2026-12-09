/-
The historical chakravala with composition shortcuts: universal first-eligible theorem.
Author: codebydaksh

Candidate extension. Imports ChakravalaSmall (hence 1A, R1, R2, 1B); changes no existing module.

`Eligible k`: k is one of 1, -1, 2, -2, 4, -4 (the additives of Vija-ganita 86).
`shortcutValue n s`: the historical value at a state s = (a, b, k), with A = |a|, B = |b|:
  k = 1                    : (A, B);
  k = 4, A odd             : the cube of (A + B sqrt n)/2, written (A (2h^2 + 2h - 1), B (2h^2 + 2h)) with
                             h = A / 2; this equals (A (A^2 - 3)/2, B (A^2 - 1)/2) (`formula_plus`);
  k = -4, A odd            : the cube (c, d) = (A (2h^2 + 2h + 2), B (2h^2 + 2h + 1)), i.e.
                             (A (A^2 + 3)/2, B (A^2 + 1)/2) (`formula_minus`), then its square (c^2 + n d^2, 2 c d);
  otherwise (k = -1, +-2, +-4 with A even): self-composition divided by |k|, ((A^2 + n B^2)/|k|, 2 A B/|k|).
`historical_fundamental`: for every non-square n > 1, every admissible run (any tie-breaking) and the first time
  u >= 1 with Eligible k_u, shortcutValue n (X u) is Mathlib's fundamental solution. No condition on n beyond
  non-square n > 1: n <= 25 is handled by the verified small cases (odd norm-4 states need n in {5, 13, 21}).
`first_eligible`: the first eligible time exists and is at most every time T >= 1 with k = 1.
`historical_run`: with T the first time >= 1 with k = 1: u <= T, and u < T exactly when k_u /= 1 (a shortcut
  is used); the shortcut saves T - u raw transitions. This counts transitions, not running time.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaSmall

namespace GanitaPramana.ChakravalaHistorical
open GanitaPramana.Chakravala GanitaPramana.ChakravalaLink GanitaPramana.ChakravalaRuns
  GanitaPramana.ChakravalaShortcut GanitaPramana.ChakravalaOddFour GanitaPramana.ChakravalaSmall

/-- The additives at which the historical method stops cycling. -/
abbrev Eligible (k : ℤ) : Prop := k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 ∨ k = 4 ∨ k = -4

/-- The value the historical method returns at a state. -/
def shortcutValue (n : ℤ) (s : State) : ℤ × ℤ :=
  if s.k = 1 then ((s.a.natAbs : ℤ), (s.b.natAbs : ℤ))
  else if s.k = 4 ∧ (s.a.natAbs : ℤ) % 2 = 1 then
    ((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) - 1),
     (s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2)))
  else if s.k = -4 ∧ (s.a.natAbs : ℤ) % 2 = 1 then
    (((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 2)) ^ 2 +
        n * ((s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 1)) ^ 2,
     2 * ((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 2)) *
        ((s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 1)))
  else
    ((((s.a.natAbs : ℤ) ^ 2 + n * (s.b.natAbs : ℤ) ^ 2) / (s.k.natAbs : ℤ)),
     ((2 * (s.a.natAbs : ℤ) * (s.b.natAbs : ℤ)) / (s.k.natAbs : ℤ)))

/-! ### The four branches of `shortcutValue` -/

theorem sv_one (n : ℤ) (s : State) (h : s.k = 1) :
    shortcutValue n s = ((s.a.natAbs : ℤ), (s.b.natAbs : ℤ)) := by
  unfold shortcutValue
  rw [ite_eq_left h]

theorem sv_plus (n : ℤ) (s : State) (h1 : s.k ≠ 1) (h2 : s.k = 4 ∧ (s.a.natAbs : ℤ) % 2 = 1) :
    shortcutValue n s =
      ((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) - 1),
       (s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2))) := by
  unfold shortcutValue
  rw [ite_eq_right h1, ite_eq_left h2]

theorem sv_minus (n : ℤ) (s : State) (h1 : s.k ≠ 1) (h2 : ¬(s.k = 4 ∧ (s.a.natAbs : ℤ) % 2 = 1))
    (h3 : s.k = -4 ∧ (s.a.natAbs : ℤ) % 2 = 1) :
    shortcutValue n s =
      (((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 2)) ^ 2 +
          n * ((s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 1)) ^ 2,
       2 * ((s.a.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 2)) *
          ((s.b.natAbs : ℤ) * (2 * ((s.a.natAbs : ℤ) / 2) ^ 2 + 2 * ((s.a.natAbs : ℤ) / 2) + 1))) := by
  unfold shortcutValue
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem sv_square (n : ℤ) (s : State) (h1 : s.k ≠ 1) (h2 : ¬(s.k = 4 ∧ (s.a.natAbs : ℤ) % 2 = 1))
    (h3 : ¬(s.k = -4 ∧ (s.a.natAbs : ℤ) % 2 = 1)) :
    shortcutValue n s =
      ((((s.a.natAbs : ℤ) ^ 2 + n * (s.b.natAbs : ℤ) ^ 2) / (s.k.natAbs : ℤ)),
       ((2 * (s.a.natAbs : ℤ) * (s.b.natAbs : ℤ)) / (s.k.natAbs : ℤ))) := by
  unfold shortcutValue
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-! ### Small helpers -/

theorem fund_of_eq {n : ℤ} {p : ℤ × ℤ} {x y : ℤ} (hp : p = (x, y)) (h : x ^ 2 - n * y ^ 2 = 1)
    (hf : Pell.IsFundamental (Pell.Solution₁.mk x y h)) :
    ∃ h' : p.1 ^ 2 - n * p.2 ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk p.1 p.2 h') := by
  subst hp
  exact ⟨h, hf⟩

theorem odd_split (A : ℤ) (h : A % 2 = 1) : A = 2 * (A / 2) + 1 := by omega

/-- With A odd and A^2 - n B^2 = +-4, B is odd too. -/
theorem b_odd (A B n : ℤ) (hA : A % 2 = 1)
    (hN : A ^ 2 - n * B ^ 2 = 4 ∨ A ^ 2 - n * B ^ 2 = -4) : B % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one B with hB | hB
  · exfalso
    obtain ⟨α, rfl⟩ : ∃ α, A = 2 * α + 1 := ⟨A / 2, by omega⟩
    obtain ⟨β, rfl⟩ : ∃ β, B = 2 * β := ⟨B / 2, by omega⟩
    rcases hN with h | h
    · exact not_two_dvd_one (z := 2 - 2 * α ^ 2 - 2 * α + 2 * n * β ^ 2) (by linear_combination h)
    · exact not_two_dvd_one (z := -2 - 2 * α ^ 2 - 2 * α + 2 * n * β ^ 2) (by linear_combination h)
  · exact hB

/-- The coded cube coordinates are the historical ones: 2 (2h^2 + 2h - 1) = A^2 - 3, 2 (2h^2 + 2h) = A^2 - 1,
2 (2h^2 + 2h + 2) = A^2 + 3, 2 (2h^2 + 2h + 1) = A^2 + 1, where h = A / 2 and A is odd. -/
theorem formula_plus (A : ℤ) (h : A % 2 = 1) :
    2 * (2 * (A / 2) ^ 2 + 2 * (A / 2) - 1) = A ^ 2 - 3 ∧ 2 * (2 * (A / 2) ^ 2 + 2 * (A / 2)) = A ^ 2 - 1 := by
  have hA := odd_split A h
  generalize A / 2 = a at hA ⊢
  subst hA
  constructor <;> ring

theorem formula_minus (A : ℤ) (h : A % 2 = 1) :
    2 * (2 * (A / 2) ^ 2 + 2 * (A / 2) + 2) = A ^ 2 + 3 ∧
      2 * (2 * (A / 2) ^ 2 + 2 * (A / 2) + 1) = A ^ 2 + 1 := by
  have hA := odd_split A h
  generalize A / 2 = a at hA ⊢
  subst hA
  constructor <;> ring

/-! ### The odd norm-4 branch -/

theorem odd_branch (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k)
    (hk4 : (X u).k = 4 ∨ (X u).k = -4) (hodd : ((X u).a.natAbs : ℤ) % 2 = 1) :
    ∃ h : (shortcutValue n (X u)).1 ^ 2 - n * (shortcutValue n (X u)).2 ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  have hAB : ((X u).a.natAbs : ℤ) ^ 2 - n * ((X u).b.natAbs : ℤ) ^ 2 = (X u).k := by
    obtain ⟨hv, -, -, -⟩ := run_inv n hn hsq X M hX.1 hX.2.1 hX.2.2 u
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact hv
  have hN : ((X u).a.natAbs : ℤ) ^ 2 - n * ((X u).b.natAbs : ℤ) ^ 2 = 4 ∨
      ((X u).a.natAbs : ℤ) ^ 2 - n * ((X u).b.natAbs : ℤ) ^ 2 = -4 := by
    rcases hk4 with h | h
    · rw [h] at hAB; exact Or.inl hAB
    · rw [h] at hAB; exact Or.inr hAB
  have hbodd := b_odd _ _ n hodd hN
  have ha := odd_split _ hodd
  have hb := odd_split _ hbodd
  have hb1B : ∀ v, 1 ≤ v → v < u → (X v).k ≠ 1 ∧ (X v).k ≠ 4 ∧ (X v).k ≠ -4 := fun v hv1 hvu =>
    ⟨fun h => hfirst v hv1 hvu (Or.inl h),
     fun h => hfirst v hv1 hvu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
     fun h => hfirst v hv1 hvu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩
  by_cases hn25 : 25 < n
  · rcases hk4 with hk | hk
    · obtain ⟨h, hf⟩ := shortcut_odd4_plus n hn25 hsq X M hX u hu hb1B hk _ _ ha hb
      have hsv := sv_plus n (X u) (by rw [hk]; decide) ⟨hk, hodd⟩
      have h' := h
      rw [← ha, ← hb] at h'
      exact fund_of_eq hsv h' (isFund_congr h h' (by rw [← ha]) (by rw [← hb]) hf)
    · obtain ⟨h, hf⟩ := shortcut_odd4_minus n hn25 hsq X M hX u hu hb1B hk _ _ ha hb
      have hne4 : ¬((X u).k = 4 ∧ ((X u).a.natAbs : ℤ) % 2 = 1) := by
        rintro ⟨h4, -⟩
        rw [hk] at h4
        exact absurd h4 (by decide)
      have hsv := sv_minus n (X u) (by rw [hk]; decide) hne4 ⟨hk, hodd⟩
      have h' := h
      rw [← ha, ← hb] at h'
      exact fund_of_eq hsv h' (isFund_congr h h' (by rw [← ha, ← hb]) (by rw [← ha, ← hb]) hf)
  · -- n <= 25: an odd norm-4 state forces n = 5 mod 8, so n is 5, 13 or 21
    have hN' : (2 * (((X u).a.natAbs : ℤ) / 2) + 1) ^ 2 - n * (2 * (((X u).b.natAbs : ℤ) / 2) + 1) ^ 2 = 4 ∨
        (2 * (((X u).a.natAbs : ℤ) / 2) + 1) ^ 2 - n * (2 * (((X u).b.natAbs : ℤ) / 2) + 1) ^ 2 = -4 := by
      rw [← ha, ← hb]
      exact hN
    have h8 := odd4_mod8 _ _ n hN'
    rcases small_list n h8 hn (by omega) with rfl | rfl | rfl
    · -- n = 5: the state at time 1 has k = -1, so no odd norm-4 state is first eligible
      exfalso
      obtain ⟨h1, -⟩ := small5 X M hX
      rcases Nat.lt_or_ge 1 u with hlt | hle
      · exact hfirst 1 le_rfl hlt (by rw [h1]; exact Or.inr (Or.inl rfl))
      · have hu1 : u = 1 := by omega
        subst hu1
        rw [h1] at hk4
        rcases hk4 with h | h <;> exact absurd h (by decide)
    · -- n = 13: the states at times 1, 2, 3 have k = 3, -3, -1
      exfalso
      obtain ⟨hk1, hk2, h3, -⟩ := small13 X M hX
      rcases (show u = 1 ∨ u = 2 ∨ u = 3 ∨ 3 < u by omega) with hu' | hu' | hu' | hu'
      · subst hu'; rw [hk1] at hk4; rcases hk4 with h | h <;> exact absurd h (by decide)
      · subst hu'; rw [hk2] at hk4; rcases hk4 with h | h <;> exact absurd h (by decide)
      · subst hu'; rw [h3] at hk4; rcases hk4 with h | h <;> exact absurd h (by decide)
      · exact hfirst 3 (by norm_num) hu' (by rw [h3]; exact Or.inr (Or.inl rfl))
    · -- n = 21: the first eligible state is (5, 1, 4) at time 1; its cube is (55, 12)
      obtain ⟨h1, -, h, hf⟩ := small21 X M hX
      rcases Nat.lt_or_ge 1 u with hlt | hle
      · exact absurd (show Eligible (X 1).k by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          (hfirst 1 le_rfl hlt)
      · have hu1 : u = 1 := by omega
        subst hu1
        have hsv : shortcutValue 21 (X 1) = (55, 12) := by
          rw [h1]
          first | decide | rfl
        exact fund_of_eq hsv h hf

/-! ### The universal theorem -/

/-- For every non-square n > 1, every admissible run and its first time u >= 1 with an eligible additive, the
historical shortcut value is Mathlib's fundamental solution. -/
theorem historical_fundamental (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hel : Eligible (X u).k)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) :
    ∃ h : (shortcutValue n (X u)).1 ^ 2 - n * (shortcutValue n (X u)).2 ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  have hb1A : (X u).k ≠ 1 → ∀ v, 1 ≤ v → v ≤ u → (X v).k ≠ 1 := fun hne v hv1 hvu => by
    rcases lt_or_eq_of_le hvu with h | h
    · exact fun hk => hfirst v hv1 h (Or.inl hk)
    · rw [h]; exact hne
  rcases hel with hk | hk | hk | hk | hk | hk
  · -- k = 1: u is the first time >= 1 with k = 1, and the value is the normalised state
    obtain ⟨T, hT1, hTk, hmin, h, hf⟩ := run_fundamental n hn hsq X M hX
    have huT : u = T := by
      rcases lt_trichotomy u T with hlt | heq | hgt
      · exact absurd hk (hmin u hu hlt)
      · exact heq
      · exact absurd (show Eligible (X T).k from Or.inl hTk) (hfirst T hT1 hgt)
    subst huT
    exact fund_of_eq (sv_one n (X u) hk) h hf
  · -- k = -1
    have hne1 : (X u).k ≠ 1 := by rw [hk]; decide
    obtain ⟨h, hf⟩ := shortcut_neg_one n hn hsq X M hX u hu (hb1A hne1) hk
    have hsv := sv_square n (X u) hne1 (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
      (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
    exact fund_of_eq hsv h hf
  · -- k = 2
    have hne1 : (X u).k ≠ 1 := by rw [hk]; decide
    obtain ⟨h, hf⟩ := shortcut_two n hn hsq X M hX u hu (hb1A hne1) (Or.inl hk)
    have hsv := sv_square n (X u) hne1 (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
      (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
    exact fund_of_eq hsv h hf
  · -- k = -2
    have hne1 : (X u).k ≠ 1 := by rw [hk]; decide
    obtain ⟨h, hf⟩ := shortcut_two n hn hsq X M hX u hu (hb1A hne1) (Or.inr hk)
    have hsv := sv_square n (X u) hne1 (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
      (by rintro ⟨h4, -⟩; rw [hk] at h4; exact absurd h4 (by decide))
    exact fund_of_eq hsv h hf
  · -- k = 4
    rcases Int.emod_two_eq_zero_or_one ((X u).a.natAbs : ℤ) with hpar | hpar
    · have hne1 : (X u).k ≠ 1 := by rw [hk]; decide
      have h2a : (2 : ℤ) ∣ (X u).a := Int.dvd_natAbs.mp (Int.dvd_of_emod_eq_zero hpar)
      obtain ⟨h, hf⟩ := shortcut_four_even n hn hsq X M hX u hu (hb1A hne1) (Or.inl hk) h2a
      have hsv := sv_square n (X u) hne1
        (by rintro ⟨-, h⟩; exact absurd (hpar.symm.trans h) (by decide))
        (by rintro ⟨-, h⟩; exact absurd (hpar.symm.trans h) (by decide))
      exact fund_of_eq hsv h hf
    · exact odd_branch n hn hsq X M hX u hu hfirst (Or.inl hk) hpar
  · -- k = -4
    rcases Int.emod_two_eq_zero_or_one ((X u).a.natAbs : ℤ) with hpar | hpar
    · have hne1 : (X u).k ≠ 1 := by rw [hk]; decide
      have h2a : (2 : ℤ) ∣ (X u).a := Int.dvd_natAbs.mp (Int.dvd_of_emod_eq_zero hpar)
      obtain ⟨h, hf⟩ := shortcut_four_even n hn hsq X M hX u hu (hb1A hne1) (Or.inr hk) h2a
      have hsv := sv_square n (X u) hne1
        (by rintro ⟨-, h⟩; exact absurd (hpar.symm.trans h) (by decide))
        (by rintro ⟨-, h⟩; exact absurd (hpar.symm.trans h) (by decide))
      exact fund_of_eq hsv h hf
    · exact odd_branch n hn hsq X M hX u hu hfirst (Or.inr hk) hpar

/-! ### Existence of the first eligible time, and the comparison with ordinary termination -/

theorem first_eligible (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) :
    ∃ u, 1 ≤ u ∧ Eligible (X u).k ∧ (∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) ∧
      ∀ T, 1 ≤ T → (X T).k = 1 → u ≤ T := by
  classical
  obtain ⟨T, hT1, hTk, -, -⟩ := run_fundamental n hn hsq X M hX
  have hex : ∃ u, 1 ≤ u ∧ Eligible (X u).k := ⟨T, hT1, Or.inl hTk⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_, ?_⟩
  · intro v hv1 hv hel
    exact Nat.find_min hex hv ⟨hv1, hel⟩
  · intro T' hT' hk
    exact Nat.find_min' hex ⟨hT', Or.inl hk⟩

/-- The historical method on any admissible run: it stops at the first eligible time u, its value is the
fundamental solution, u <= T for the first time T >= 1 with k = 1, and u < T exactly when a shortcut
(k_u /= 1) is applied. -/
theorem historical_run (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) :
    ∃ u T : ℕ, 1 ≤ u ∧ Eligible (X u).k ∧ (∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) ∧
      1 ≤ T ∧ (X T).k = 1 ∧ (∀ v, 1 ≤ v → v < T → (X v).k ≠ 1) ∧
      u ≤ T ∧ (u < T ↔ (X u).k ≠ 1) ∧
      ∃ h : (shortcutValue n (X u)).1 ^ 2 - n * (shortcutValue n (X u)).2 ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨u, hu, hel, hfirst, hle⟩ := first_eligible n hn hsq X M hX
  obtain ⟨T, hT1, hTk, hmin, -, -⟩ := run_fundamental n hn hsq X M hX
  have huT := hle T hT1 hTk
  refine ⟨u, T, hu, hel, hfirst, hT1, hTk, hmin, huT, ⟨fun hlt => hmin u hu hlt, fun hne => ?_⟩,
    historical_fundamental n hn hsq X M hX u hu hel hfirst⟩
  rcases lt_or_eq_of_le huT with hlt | heq
  · exact hlt
  · exact absurd (show (X u).k = 1 by rw [heq]; exact hTk) hne

end GanitaPramana.ChakravalaHistorical

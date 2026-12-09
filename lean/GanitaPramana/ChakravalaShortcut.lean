/-
Option 1: the historical composition shortcut by squaring (tulya-bhavana followed by division, Vija-ganita 79, 86).
Author: codebydaksh

Candidate extension. Imports Extensions A and B and changes no existing module.

Let (X, M) be an admissible run (ChakravalaRuns.Admissible, any tie-breaking) and u >= 1 a time with no k = +1 at
times 1..u. Write A = |a_u|, B = |b_u|, K = |k_u|. Composing (A, B, k) with itself gives (A^2 + n B^2, 2 A B, k^2);
dividing the roots by K (rule 79) gives
  sigma = ((A^2 + n B^2) / K, 2 A B / K).
`shortcut_square`: whenever both divisions are exact, sigma is Mathlib's fundamental solution.
Corollaries: the divisions are exact, so the shortcut is valid, when
  k = -1 (`shortcut_neg_one`), k = +2 or -2 (`shortcut_two`), k = +4 or -4 with a even (`shortcut_four_even`).
Not covered: k = +4 or -4 with a, b odd. There the halved roots are not integral after one composition and the text
composes again (n = 61, Colebrooke p. 178). That case is checked numerically only (n <= 1500, random tie-breaking,
0 failures); its proof would need the unit group of Z[(1 + sqrt n)/2], which is not developed here.
Proof idea: sigma has norm 1 and positive coordinates, so sigma = eps^m for the fundamental eps (Mathlib). The state at
time u lies at a stage strictly before the terminal stage, so A <= eps.x, B <= eps.y and A + B < eps.x + eps.y. Hence
sigma.y <= 2 A B < 2 eps.x eps.y = (eps^2).y, which forces m = 1.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaSteps

namespace GanitaPramana.ChakravalaShortcut
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaCF GanitaPramana.PellMin GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaSteps

/-! ### Monotonicity facts about the continued fraction and the skip count -/

theorem p1_mono (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) :
    ∀ k : ℕ, (PellCF.cf n r i).p1 ≤ (PellCF.cf n r (i + k)).p1
  | 0 => le_rfl
  | k + 1 => by
    have ih := p1_mono n r hn hr1 hr2 i k
    have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn hr1 hr2]
    obtain ⟨-, hp1, -, hp2, -⟩ := cf_nonneg n r hr1 hr2 hr0 (i + k)
    have ha := a_ge_one n r hn hr1 hr2 (i + k)
    have hm := mul_le_mul_of_nonneg_right ha hp1
    show (PellCF.cf n r i).p1 ≤ (r + (PellCF.cf n r (i + k)).P) / (PellCF.cf n r (i + k)).Q *
      (PellCF.cf n r (i + k)).p1 + (PellCF.cf n r (i + k)).p2
    linarith

theorem p1_ge_one (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) :
    1 ≤ (PellCF.cf n r i).p1 := by
  have h := p1_mono n r hn hr1 hr2 0 i
  rw [Nat.zero_add] at h
  have h0 : (PellCF.cf n r 0).p1 = 1 := rfl
  linarith

theorem q1_ge_one (n r : ℤ) (hn : 1 < n) (hr1 : r ^ 2 < n) (hr2 : n < (r + 1) ^ 2) (i : ℕ) (hi : 1 ≤ i) :
    1 ≤ (PellCF.cf n r i).q1 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i - 1, by omega⟩
  have h := q1_mono n r hn hr1 hr2 1 k
  have h1 : (PellCF.cf n r 1).q1 = 1 := by
    show (r + 0) / 1 * 0 + 1 = 1
    simp
  linarith

theorem skipCount_mono (n r : ℤ) (X : ℕ → State) : Monotone (skipCount n r X) :=
  monotone_nat_of_le_succ fun t => by
    simp only [skipCount]
    exact Nat.le_add_right _ _

/-! ### The arithmetic core -/

/-- If (A, B) is no larger than the fundamental solution eps coordinatewise, strictly smaller in sum, and the
self-composition of (A, B, k) divides exactly by K = |k|, the quotient is eps. -/
theorem square_core (n : ℤ) (hn : 0 < n) (ε : Pell.Solution₁ n) (hε : Pell.IsFundamental ε)
    (A B K k c d : ℤ) (hAB : A ^ 2 - n * B ^ 2 = k) (hKk : K ^ 2 = k ^ 2) (hK1 : 1 ≤ K)
    (hc : A ^ 2 + n * B ^ 2 = K * c) (hd : 2 * A * B = K * d) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hAx : A ≤ ε.x) (hBy : B ≤ ε.y) (hlt : A + B < ε.x + ε.y) :
    ∃ h : c ^ 2 - n * d ^ 2 = 1, Pell.IsFundamental (Pell.Solution₁.mk c d h) := by
  have hK0 : K ≠ 0 := by intro h; rw [h] at hK1; norm_num at hK1
  have hnorm : c ^ 2 - n * d ^ 2 = 1 := by
    have h2 : K ^ 2 * (c ^ 2 - n * d ^ 2) = K ^ 2 * 1 := by
      linear_combination (-(K * c + (A ^ 2 + n * B ^ 2))) * hc + n * (2 * A * B + K * d) * hd +
        (A ^ 2 - n * B ^ 2 + k) * hAB - hKk
    exact mul_left_cancel₀ (pow_ne_zero 2 hK0) h2
  have hB2 : 0 < B ^ 2 := pow_pos (by linarith) 2
  have hS : 0 < A ^ 2 + n * B ^ 2 := by linarith [sq_nonneg A, mul_pos hn hB2]
  have hAB0 : 0 < A * B := mul_pos (by linarith) (by linarith)
  have hc0 : 0 < c := by
    by_contra h
    push_neg at h
    nlinarith
  have hd0 : 0 < d := by
    by_contra h
    push_neg at h
    nlinarith
  have hdle : d ≤ 2 * A * B := by nlinarith
  have hlt2 : A * B < ε.x * ε.y := by
    rcases lt_or_eq_of_le hBy with hB | hB
    · nlinarith
    · have hA : A < ε.x := by linarith
      nlinarith
  obtain ⟨m, hm⟩ := Pell.IsFundamental.eq_pow_of_nonneg hε
    (show 0 < (Pell.Solution₁.mk c d hnorm).x by rw [Pell.Solution₁.x_mk]; exact hc0)
    (show 0 ≤ (Pell.Solution₁.mk c d hnorm).y by rw [Pell.Solution₁.y_mk]; exact hd0.le)
  have hy := congrArg Pell.Solution₁.y hm
  rw [Pell.Solution₁.y_mk] at hy
  match m, hm, hy with
  | 0, _, hy =>
    rw [pow_zero, Pell.Solution₁.y_one] at hy
    exact absurd hy hd0.ne'
  | 1, hm, _ =>
    refine ⟨hnorm, ?_⟩
    rw [hm, pow_one]
    exact hε
  | m + 2, _, hy =>
    have hs := hε.y_strictMono.monotone (show ((2 : ℕ) : ℤ) ≤ ((m + 2 : ℕ) : ℤ) by push_cast; omega)
    simp only [zpow_natCast] at hs
    rw [pow_two, Pell.Solution₁.y_mul, ← hy] at hs
    have hcomm : ε.y * ε.x = ε.x * ε.y := mul_comm _ _
    exfalso
    linarith

/-! ### The shortcut along an arbitrary admissible run -/

/-- Option 1, main theorem. At any time u >= 1 of an admissible run before its first k = +1, if the
self-composition of (|a_u|, |b_u|, k_u) divides exactly by |k_u|, the quotient is the fundamental solution. -/
theorem shortcut_square (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hbefore : ∀ v, 1 ≤ v → v ≤ u → (X v).k ≠ 1)
    (hdx : ((X u).k.natAbs : ℤ) ∣ ((X u).a.natAbs : ℤ) ^ 2 + n * ((X u).b.natAbs : ℤ) ^ 2)
    (hdy : ((X u).k.natAbs : ℤ) ∣ 2 * ((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ)) :
    ∃ h : ((((X u).a.natAbs : ℤ) ^ 2 + n * ((X u).b.natAbs : ℤ) ^ 2) / ((X u).k.natAbs : ℤ)) ^ 2 -
        n * ((2 * ((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ)) / ((X u).k.natAbs : ℤ)) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨hr1', hr2⟩ := ChakravalaProgram.isqrt_bounds n (by linarith)
  have hr1 : ((isqrt n.toNat : ℕ) : ℤ) ^ 2 < n := lt_of_le_of_ne hr1' (hsq _)
  set r : ℤ := ((isqrt n.toNat : ℕ) : ℤ)
  have hr0 : 0 ≤ r := by linarith [r_ge_one n r hn hr1 hr2]
  -- the terminal time and the fundamental solution
  obtain ⟨T, hT1, hTk, -, hsol, hfund⟩ := run_fundamental n hn hsq X M hX
  have huT : u < T := by
    by_contra hc
    exact hbefore T hT1 (by omega) hTk
  -- stages at times u and T
  obtain ⟨i, hri, hui, -, -⟩ := run_visit n r hn hsq hr1 hr2 X M hX u
  obtain ⟨j, hrj, -, -, -⟩ := run_visit n r hn hsq hr1 hr2 X M hX T
  have hci := stage_count n r hn hsq hr1 hr2 X M hX u i hri
  have hcj := stage_count n r hn hsq hr1 hr2 X M hX T j hrj
  have hsk := skipCount_mono n r X huT.le
  have hij : i < j := by omega
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  -- coordinates
  obtain ⟨e, he, hs⟩ := hri
  obtain ⟨e', he', hs'⟩ := hrj
  obtain ⟨-, hpi, hqi, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 i
  obtain ⟨-, hpj, hqj, -, -⟩ := cf_nonneg n r hr1 hr2 hr0 (i + k)
  have hA : ((X u).a.natAbs : ℤ) = (PellCF.cf n r i).p1 := by rw [hs]; exact natAbs_pm e _ he hpi
  have hB : ((X u).b.natAbs : ℤ) = (PellCF.cf n r i).q1 := by rw [hs]; exact natAbs_pm e _ he hqi
  have hP : ((X T).a.natAbs : ℤ) = (PellCF.cf n r (i + k)).p1 := by
    rw [hs']; exact natAbs_pm e' _ he' hpj
  have hQ : ((X T).b.natAbs : ℤ) = (PellCF.cf n r (i + k)).q1 := by
    rw [hs']; exact natAbs_pm e' _ he' hqj
  have hsum := sum_lt n r hn hr1 hr2
  have hstrict : (PellCF.cf n r i).p1 + (PellCF.cf n r i).q1 <
      (PellCF.cf n r (i + k)).p1 + (PellCF.cf n r (i + k)).q1 :=
    (strictMono_nat_of_lt_succ (f := fun t => (PellCF.cf n r t).p1 + (PellCF.cf n r t).q1) hsum)
      (show i < i + k by omega)
  -- the norm and the divisor
  obtain ⟨hv, -, hk0, -⟩ := run_inv n hn hsq X M hX.1 hX.2.1 hX.2.2 u
  have hAB : ((X u).a.natAbs : ℤ) ^ 2 - n * ((X u).b.natAbs : ℤ) ^ 2 = (X u).k := by
    rw [Int.natAbs_sq, Int.natAbs_sq]; exact hv
  have hKk : ((X u).k.natAbs : ℤ) ^ 2 = (X u).k ^ 2 := Int.natAbs_sq _
  have hK1 : 1 ≤ ((X u).k.natAbs : ℤ) := by
    have := Int.natAbs_pos.mpr hk0
    omega
  have hK0 : ((X u).k.natAbs : ℤ) ≠ 0 := by omega
  obtain ⟨c, hc⟩ := hdx
  obtain ⟨d, hd⟩ := hdy
  rw [hc, hd, Int.mul_ediv_cancel_left c hK0, Int.mul_ediv_cancel_left d hK0]
  have hεx : (Pell.Solution₁.mk _ _ hsol).x = ((X T).a.natAbs : ℤ) := Pell.Solution₁.x_mk _ _ _
  have hεy : (Pell.Solution₁.mk _ _ hsol).y = ((X T).b.natAbs : ℤ) := Pell.Solution₁.y_mk _ _ _
  refine square_core n (by linarith) _ hfund _ _ _ _ c d hAB hKk hK1 hc hd ?_ ?_ ?_ ?_ ?_
  · rw [hA]; exact p1_ge_one n r hn hr1 hr2 i
  · rw [hB]; exact q1_ge_one n r hn hr1 hr2 i (by omega)
  · rw [hεx, hA, hP]; exact p1_mono n r hn hr1 hr2 i k
  · rw [hεy, hB, hQ]; exact q1_mono n r hn hr1 hr2 i k
  · rw [hεx, hεy, hA, hB, hP, hQ]; exact hstrict

/-! ### The cases named in the text (Vija-ganita 86: additives one, two, four) -/

theorem shortcut_neg_one (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hbefore : ∀ v, 1 ≤ v → v ≤ u → (X v).k ≠ 1)
    (hk : (X u).k = -1) :
    ∃ h : ((((X u).a.natAbs : ℤ) ^ 2 + n * ((X u).b.natAbs : ℤ) ^ 2) / ((X u).k.natAbs : ℤ)) ^ 2 -
        n * ((2 * ((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ)) / ((X u).k.natAbs : ℤ)) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  have hK : ((X u).k.natAbs : ℤ) = 1 := by simp [hk]
  exact shortcut_square n hn hsq X M hX u hu hbefore (by rw [hK]; exact one_dvd _)
    (by rw [hK]; exact one_dvd _)

theorem shortcut_two (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hbefore : ∀ v, 1 ≤ v → v ≤ u → (X v).k ≠ 1)
    (hk : (X u).k = 2 ∨ (X u).k = -2) :
    ∃ h : ((((X u).a.natAbs : ℤ) ^ 2 + n * ((X u).b.natAbs : ℤ) ^ 2) / ((X u).k.natAbs : ℤ)) ^ 2 -
        n * ((2 * ((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ)) / ((X u).k.natAbs : ℤ)) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨hv, -, -, -⟩ := run_inv n hn hsq X M hX.1 hX.2.1 hX.2.2 u
  have hv' : (X u).a ^ 2 - n * (X u).b ^ 2 = (X u).k := hv
  have hK : ((X u).k.natAbs : ℤ) = 2 := by rcases hk with h | h <;> simp [h]
  refine shortcut_square n hn hsq X M hX u hu hbefore ?_ ?_
  · rw [hK, Int.natAbs_sq, Int.natAbs_sq]
    rcases hk with h | h <;> rw [h] at hv'
    · exact ⟨(X u).a ^ 2 - 1, by linear_combination -hv'⟩
    · exact ⟨(X u).a ^ 2 + 1, by linear_combination -hv'⟩
  · rw [hK]
    exact ⟨((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ), by ring⟩

theorem shortcut_four_even (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hbefore : ∀ v, 1 ≤ v → v ≤ u → (X v).k ≠ 1)
    (hk : (X u).k = 4 ∨ (X u).k = -4) (ha : 2 ∣ (X u).a) :
    ∃ h : ((((X u).a.natAbs : ℤ) ^ 2 + n * ((X u).b.natAbs : ℤ) ^ 2) / ((X u).k.natAbs : ℤ)) ^ 2 -
        n * ((2 * ((X u).a.natAbs : ℤ) * ((X u).b.natAbs : ℤ)) / ((X u).k.natAbs : ℤ)) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨hv, -, -, -⟩ := run_inv n hn hsq X M hX.1 hX.2.1 hX.2.2 u
  have hv' : (X u).a ^ 2 - n * (X u).b ^ 2 = (X u).k := hv
  have hK : ((X u).k.natAbs : ℤ) = 4 := by rcases hk with h | h <;> simp [h]
  obtain ⟨t, ht⟩ := Int.dvd_natAbs.mpr ha
  obtain ⟨s, hs⟩ := ha
  refine shortcut_square n hn hsq X M hX u hu hbefore ?_ ?_
  · rw [hK, Int.natAbs_sq, Int.natAbs_sq, hs]
    rw [hs] at hv'
    rcases hk with h | h <;> rw [h] at hv'
    · exact ⟨2 * s ^ 2 - 1, by linear_combination -hv'⟩
    · exact ⟨2 * s ^ 2 + 1, by linear_combination -hv'⟩
  · rw [hK, ht]
    exact ⟨t * ((X u).b.natAbs : ℤ), by ring⟩

end GanitaPramana.ChakravalaShortcut

/-
Tie-independence of Bhaskara's rule: all admissible runs have the same |k| at every time.
Author: codebydaksh

Candidate extension. Imports ChakravalaTieLocal and ChakravalaHistExamples; changes no existing module.

`SEquiv s t`: equal signed k, and (a, b) equal or both negated.
`best_equiv`: equivalent states have the same best multipliers. `step_equiv_best`: one step with the same best
  multiplier keeps states equivalent (exact products and cancellation of the nonzero k).
`j_all`: for any two admissible runs X, Y and every t, either X t ~ Y t, or |k| agree at t, |k| >= 2 at t and
  X (t+1) ~ Y (t+1). Ordinary induction on t; a disagreement of multipliers is closed by
  `ChakravalaTieLocal.diamond_run`.
Consequences: |(X t).k| = |(Y t).k| (`abs_k_eq`); |(X t).k| = 1 gives (X t).k = (Y t).k (`unit_k_eq`);
  eligibility and k = 1 agree pointwise (`elig_eq`, `one_eq`); first eligible times and first k = 1 times agree
  (`first_elig_eq`, `first_one_eq`, `common_times`).
`univ_5`, `univ_13`, `univ_21`, `univ_61`: the kernel-checked counts of `rawRun` (U = 1, 3, 1, 2; T = 2, 6, 4, 14)
  hold for every admissible run, whatever its tie-breaks. The continued-fraction counts are not stated.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaTieLocal
import GanitaPramana.ChakravalaHistExamples

namespace GanitaPramana.ChakravalaTieIndep
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaProgram GanitaPramana.ChakravalaHistorical
  GanitaPramana.ChakravalaPrefix GanitaPramana.ChakravalaTieLocal

/-! ### Equivalent states -/

/-- Equal signed k; (a, b) equal or both negated. -/
def SEquiv (s t : State) : Prop :=
  s.k = t.k ∧ ((s.a = t.a ∧ s.b = t.b) ∨ (s.a = -t.a ∧ s.b = -t.b))

theorem equiv_refl (s : State) : SEquiv s s := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem equiv_trans {s t u : State} (h1 : SEquiv s t) (h2 : SEquiv t u) : SEquiv s u := by
  obtain ⟨hk1, h1⟩ := h1
  obtain ⟨hk2, h2⟩ := h2
  refine ⟨hk1.trans hk2, ?_⟩
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

/-- Equivalent states have the same class of admissible multipliers. -/
theorem dvd_equiv {s t : State} (h : SEquiv s t) (x : ℤ) :
    s.k ∣ s.a + s.b * x ↔ t.k ∣ t.a + t.b * x := by
  obtain ⟨hk, hab⟩ := h
  rw [hk]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · have e : s.a + s.b * x = -(t.a + t.b * x) := by rw [ha, hb]; ring
    rw [e, dvd_neg]

/-- Equivalent states have the same best multipliers. -/
theorem best_equiv (n : ℤ) {s t : State} (h : SEquiv s t) (m : ℤ) : BestIn n s m ↔ BestIn n t m := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (dvd_equiv h m).mp h2, fun x hx hdx => h3 x hx ((dvd_equiv h x).mpr hdx)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (dvd_equiv h m).mpr h2, fun x hx hdx => h3 x hx ((dvd_equiv h x).mp hdx)⟩

/-- One step with the same multiplier keeps states equivalent, when the divisions at s are exact. -/
theorem step_equiv (n m : ℤ) (s t : State) (h : SEquiv s t) (hk : s.k ≠ 0)
    (h2 : s.k ∣ s.a + s.b * m) (h1 : s.k ∣ s.a * m + n * s.b) :
    SEquiv (step n m s) (step n m t) := by
  obtain ⟨hkk, hab⟩ := h
  have ka : (step n m s).k = (step n m t).k := by
    show (m ^ 2 - n) / s.k = (m ^ 2 - n) / t.k
    rw [hkk]
  refine ⟨ka, ?_⟩
  have eas : (step n m s).a * s.k = s.a * m + n * s.b := Int.ediv_mul_cancel h1
  have ebs : (step n m s).b * s.k = s.a + s.b * m := Int.ediv_mul_cancel h2
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h1' : t.k ∣ t.a * m + n * t.b := by
      rw [← hkk, ← ha, ← hb]
      exact h1
    have h2' : t.k ∣ t.a + t.b * m := by
      rw [← hkk, ← ha, ← hb]
      exact h2
    have eat : (step n m t).a * t.k = t.a * m + n * t.b := Int.ediv_mul_cancel h1'
    have ebt : (step n m t).b * t.k = t.a + t.b * m := Int.ediv_mul_cancel h2'
    rw [← hkk] at eat ebt
    left
    constructor
    · exact mul_right_cancel₀ hk (by linear_combination eas - eat + m * ha + n * hb)
    · exact mul_right_cancel₀ hk (by linear_combination ebs - ebt + ha + m * hb)
  · have h1' : t.k ∣ t.a * m + n * t.b := by
      have e : t.a * m + n * t.b = -(s.a * m + n * s.b) := by rw [ha, hb]; ring
      rw [e, ← hkk]
      exact dvd_neg.mpr h1
    have h2' : t.k ∣ t.a + t.b * m := by
      have e : t.a + t.b * m = -(s.a + s.b * m) := by rw [ha, hb]; ring
      rw [e, ← hkk]
      exact dvd_neg.mpr h2
    have eat : (step n m t).a * t.k = t.a * m + n * t.b := Int.ediv_mul_cancel h1'
    have ebt : (step n m t).b * t.k = t.a + t.b * m := Int.ediv_mul_cancel h2'
    rw [← hkk] at eat ebt
    right
    constructor
    · exact mul_right_cancel₀ hk (by linear_combination eas + eat + m * ha + n * hb)
    · exact mul_right_cancel₀ hk (by linear_combination ebs + ebt + ha + m * hb)

/-- The same, for a best multiplier at a run state. -/
theorem step_equiv_best (n : ℤ) (s t : State) (hv : Valid n s) (hab : IsCoprime s.a s.b)
    (hk : s.k ≠ 0) (h : SEquiv s t) (m : ℤ) (hb : BestIn n s m) :
    SEquiv (step n m s) (step n m t) := by
  have hbk := coprime_b_k n s hv hab
  obtain ⟨-, h1⟩ := divides_of_coprime n _ _ _ _ hv hbk hb.2.1
  exact step_equiv n m s t h hk hb.2.1 h1

/-! ### The global invariant -/

/-- For any two admissible runs: at every time the states are equivalent, or the time is the middle of a
diamond (equal |k| >= 2 and equivalent states one step later). -/
theorem j_all (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') :
    ∀ t, SEquiv (X t) (Y t) ∨
      (|(X t).k| = |(Y t).k| ∧ 2 ≤ |(X t).k| ∧ SEquiv (X (t + 1)) (Y (t + 1))) := by
  have hX' : X 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (X t) (M t)) ∧
      (∀ t, X (t + 1) = step n (M t) (X t)) := hX
  have hY' : Y 0 = ⟨1, 0, 1⟩ ∧ (∀ t, BestIn n (Y t) (M' t)) ∧
      (∀ t, Y (t + 1) = step n (M' t) (Y t)) := hY
  obtain ⟨h0X, hbX, hsX⟩ := hX'
  obtain ⟨h0Y, hbY, hsY⟩ := hY'
  intro t
  induction t with
  | zero =>
    left
    rw [h0X, h0Y]
    exact equiv_refl _
  | succ t ih =>
    rcases ih with hE | ⟨-, -, hE1⟩
    · obtain ⟨hv, hab, hk, hkn⟩ := run_inv n hn hsq X M h0X hbX hsX t
      have hbY' : BestIn n (X t) (M' t) := (best_equiv n hE (M' t)).mpr (hbY t)
      by_cases hm : M t = M' t
      · left
        rw [hsX t, hsY t, ← hm]
        exact step_equiv_best n (X t) (Y t) hv hab hk hE (M t) (hbX t)
      · right
        obtain ⟨f1, f2, hf1, hf2, hKe, h2, hke, hae, hbe⟩ :=
          diamond_run n hn hsq X M hX t (M t) (M' t) (hbX t) hbY' hm
        have hEY1 : SEquiv (step n (M' t) (X t)) (Y (t + 1)) := by
          rw [hsY t]
          exact step_equiv_best n (X t) (Y t) hv hab hk hE (M' t) hbY'
        obtain ⟨hv2, hab2, hk2, -⟩ := inv_step n hsq (X t) (M' t) hv hab hk hkn hbY'
        have hM1 : M (t + 1) = f1 := hf1 _ (by rw [← hsX t]; exact hbX (t + 1))
        have hbY1 : BestIn n (step n (M' t) (X t)) (M' (t + 1)) :=
          (best_equiv n hEY1 _).mpr (hbY (t + 1))
        have hM1' : M' (t + 1) = f2 := hf2 _ hbY1
        have hbf2 : BestIn n (step n (M' t) (X t)) f2 := by
          rw [← hM1']
          exact hbY1
        have hEY2 : SEquiv (step n f2 (step n (M' t) (X t))) (Y (t + 1 + 1)) := by
          rw [hsY (t + 1), hM1']
          exact step_equiv_best n _ _ hv2 hab2 hk2 hEY1 f2 hbf2
        have hEX2 : X (t + 1 + 1) = step n f1 (step n (M t) (X t)) := by
          rw [hsX (t + 1), hM1, hsX t]
        have hEnd : SEquiv (step n f1 (step n (M t) (X t))) (step n f2 (step n (M' t) (X t))) :=
          ⟨hke, Or.inr ⟨hae, hbe⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hsX t, ← hEY1.1]
          exact hKe
        · rw [hsX t]
          exact h2
        · rw [hEX2]
          exact equiv_trans hEnd hEY2
    · exact Or.inl hE1

/-! ### Consequences -/

/-- |k| is the same at every time in every admissible run. -/
theorem abs_k_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') (t : ℕ) :
    |(X t).k| = |(Y t).k| := by
  rcases j_all n hn hsq X M Y M' hX hY t with hE | ⟨h, -, -⟩
  · rw [hE.1]
  · exact h

/-- Where |k| = 1, the signed k agree. -/
theorem unit_k_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') (t : ℕ)
    (h1 : |(X t).k| = 1) : (X t).k = (Y t).k := by
  rcases j_all n hn hsq X M Y M' hX hY t with hE | ⟨-, h2, -⟩
  · exact hE.1
  · omega

/-- Eligibility depends only on |k|. -/
theorem elig_abs (k k' : ℤ) (h : |k| = |k'|) : Eligible k ↔ Eligible k' := by
  rcases abs_eq_abs.mp h with rfl | rfl
  · exact Iff.rfl
  · constructor <;> intro h' <;> unfold Eligible at h' ⊢ <;> omega

/-- Eligibility agrees pointwise. -/
theorem elig_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') (t : ℕ) :
    Eligible (X t).k ↔ Eligible (Y t).k :=
  elig_abs _ _ (abs_k_eq n hn hsq X M Y M' hX hY t)

/-- k = 1 agrees pointwise. -/
theorem one_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') (t : ℕ) :
    (X t).k = 1 ↔ (Y t).k = 1 := by
  have habs := abs_k_eq n hn hsq X M Y M' hX hY t
  constructor
  · intro h
    have hu : |(X t).k| = 1 := by rw [h, abs_one]
    rw [← unit_k_eq n hn hsq X M Y M' hX hY t hu]
    exact h
  · intro h
    have hu : |(X t).k| = 1 := by rw [habs, h, abs_one]
    rw [unit_k_eq n hn hsq X M Y M' hX hY t hu]
    exact h

/-- First eligible times agree. -/
theorem first_elig_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M')
    (u v : ℕ) (hu1 : 1 ≤ u) (hu : Eligible (X u).k) (hfu : ∀ w, 1 ≤ w → w < u → ¬ Eligible (X w).k)
    (hv1 : 1 ≤ v) (hv : Eligible (Y v).k) (hfv : ∀ w, 1 ≤ w → w < v → ¬ Eligible (Y w).k) :
    u = v := by
  have hel := elig_eq n hn hsq X M Y M' hX hY
  rcases lt_trichotomy u v with h | h | h
  · exact absurd ((hel u).mp hu) (hfv u hu1 h)
  · exact h
  · exact absurd ((hel v).mpr hv) (hfu v hv1 h)

/-- First k = 1 times agree. -/
theorem first_one_eq (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M')
    (u v : ℕ) (hu1 : 1 ≤ u) (hu : (X u).k = 1) (hfu : ∀ w, 1 ≤ w → w < u → (X w).k ≠ 1)
    (hv1 : 1 ≤ v) (hv : (Y v).k = 1) (hfv : ∀ w, 1 ≤ w → w < v → (Y w).k ≠ 1) : u = v := by
  have hone := one_eq n hn hsq X M Y M' hX hY
  rcases lt_trichotomy u v with h | h | h
  · exact absurd ((hone u).mp hu) (hfv u hu1 h)
  · exact h
  · exact absurd ((hone v).mpr hv) (hfu v hv1 h)

/-- Any two admissible runs share their first eligible time U and their first k = 1 time T, with U <= T. -/
theorem common_times (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M') :
    ∃ U T : ℕ, 1 ≤ U ∧ U ≤ T ∧ Eligible (X U).k ∧ Eligible (Y U).k ∧
      (∀ w, 1 ≤ w → w < U → ¬ Eligible (X w).k ∧ ¬ Eligible (Y w).k) ∧
      (X T).k = 1 ∧ (Y T).k = 1 ∧ (∀ w, 1 ≤ w → w < T → (X w).k ≠ 1 ∧ (Y w).k ≠ 1) := by
  have hel := elig_eq n hn hsq X M Y M' hX hY
  have hone := one_eq n hn hsq X M Y M' hX hY
  obtain ⟨U, hU1, hUel, hUfirst, hUle⟩ := first_eligible n hn hsq X M hX
  obtain ⟨T, hT1, hTk, hTfirst, -⟩ := run_fundamental n hn hsq X M hX
  refine ⟨U, T, hU1, hUle T hT1 hTk, hUel, (hel U).mp hUel, ?_, hTk, (hone T).mp hTk, ?_⟩
  · intro w hw1 hw
    exact ⟨hUfirst w hw1 hw, fun h => hUfirst w hw1 hw ((hel w).mpr h)⟩
  · intro w hw1 hw
    exact ⟨hTfirst w hw1 hw, fun h => hTfirst w hw1 hw ((hone w).mpr h)⟩

/-! ### The four examples, for every admissible run -/

theorem univ_5 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 5 X M) :
    ((X 2).k = 1 ∧ ∀ t, t < 1 → (X (t + 1)).k ≠ 1) ∧
      (Eligible (X 1).k ∧ ∀ t, t < 0 → ¬ Eligible (X (t + 1)).k) := by
  have hR := rawRun_admissible 5 (by norm_num) ChakravalaSmall.not_sq5
  have hone := one_eq 5 (by norm_num) ChakravalaSmall.not_sq5 X M _ _ hX hR
  have hel := elig_eq 5 (by norm_num) ChakravalaSmall.not_sq5 X M _ _ hX hR
  obtain ⟨r1, r2⟩ := ChakravalaHistExamples.raw_5
  obtain ⟨e1, e2⟩ := ChakravalaHistExamples.elig_5
  exact ⟨⟨(hone 2).mpr r1, fun t ht h => r2 t ht ((hone (t + 1)).mp h)⟩,
    ⟨(hel 1).mpr e1, fun t ht h => e2 t ht ((hel (t + 1)).mp h)⟩⟩

theorem univ_13 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 13 X M) :
    ((X 6).k = 1 ∧ ∀ t, t < 5 → (X (t + 1)).k ≠ 1) ∧
      (Eligible (X 3).k ∧ ∀ t, t < 2 → ¬ Eligible (X (t + 1)).k) := by
  have hR := rawRun_admissible 13 (by norm_num) ChakravalaSmall.not_sq13
  have hone := one_eq 13 (by norm_num) ChakravalaSmall.not_sq13 X M _ _ hX hR
  have hel := elig_eq 13 (by norm_num) ChakravalaSmall.not_sq13 X M _ _ hX hR
  obtain ⟨r1, r2⟩ := ChakravalaHistExamples.raw_13
  obtain ⟨e1, e2⟩ := ChakravalaHistExamples.elig_13
  exact ⟨⟨(hone 6).mpr r1, fun t ht h => r2 t ht ((hone (t + 1)).mp h)⟩,
    ⟨(hel 3).mpr e1, fun t ht h => e2 t ht ((hel (t + 1)).mp h)⟩⟩

theorem univ_21 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 21 X M) :
    ((X 4).k = 1 ∧ ∀ t, t < 3 → (X (t + 1)).k ≠ 1) ∧
      (Eligible (X 1).k ∧ ∀ t, t < 0 → ¬ Eligible (X (t + 1)).k) := by
  have hR := rawRun_admissible 21 (by norm_num) ChakravalaSmall.not_sq21
  have hone := one_eq 21 (by norm_num) ChakravalaSmall.not_sq21 X M _ _ hX hR
  have hel := elig_eq 21 (by norm_num) ChakravalaSmall.not_sq21 X M _ _ hX hR
  obtain ⟨r1, r2⟩ := ChakravalaHistExamples.raw_21
  obtain ⟨e1, e2⟩ := ChakravalaHistExamples.elig_21
  exact ⟨⟨(hone 4).mpr r1, fun t ht h => r2 t ht ((hone (t + 1)).mp h)⟩,
    ⟨(hel 1).mpr e1, fun t ht h => e2 t ht ((hel (t + 1)).mp h)⟩⟩

theorem univ_61 (X : ℕ → State) (M : ℕ → ℤ) (hX : Admissible 61 X M) :
    ((X 14).k = 1 ∧ ∀ t, t < 13 → (X (t + 1)).k ≠ 1) ∧
      (Eligible (X 2).k ∧ ∀ t, t < 1 → ¬ Eligible (X (t + 1)).k) := by
  have hR := rawRun_admissible 61 (by norm_num) ChakravalaSmall.not_sq61
  have hone := one_eq 61 (by norm_num) ChakravalaSmall.not_sq61 X M _ _ hX hR
  have hel := elig_eq 61 (by norm_num) ChakravalaSmall.not_sq61 X M _ _ hX hR
  obtain ⟨r1, r2⟩ := ChakravalaHistExamples.raw_61
  obtain ⟨e1, e2⟩ := ChakravalaHistExamples.elig_61
  exact ⟨⟨(hone 14).mpr r1, fun t ht h => r2 t ht ((hone (t + 1)).mp h)⟩,
    ⟨(hel 2).mpr e1, fun t ht h => e2 t ht ((hel (t + 1)).mp h)⟩⟩

end GanitaPramana.ChakravalaTieIndep

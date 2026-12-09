/-
Finite-prefix admissibility: every valid finite execution prefix extends to an admissible run.
Author: codebydaksh

Candidate extension. Imports ChakravalaHistorical; independent of the executable algorithm; changes no existing
module.

A valid prefix of length N: states X 0 .. X N and multipliers M 0 .. M (N-1) with X 0 = (1, 0, 1), every M t a
best choice at X t (any tie-break) and X (t+1) = step n (M t) X t, for t < N. Nothing is assumed about X or M
beyond N.
`inv_step`: one best step preserves the run invariants (equation, coprimality of a and b, k /= 0, k^2 < n). Its
  proof is the inductive step of `ChakravalaLink.run_inv`, stated for a single state.
`prefix_extends`: the prefix extends to an admissible run that agrees with it on times 0 .. N (states) and
  0 .. N-1 (multipliers): after time N the deterministic rule `choose` is used (`ChakravalaChoose.choose_best`).
`prefix_historical`: if the prefix contains its first eligible time u (1 <= u <= N), the historical value at X u is
  the fundamental solution. So the universal theorem applies to every finite execution, not only to infinite runs.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaHistorical

namespace GanitaPramana.ChakravalaPrefix
open GanitaPramana.Chakravala GanitaPramana.ChakravalaCoprime GanitaPramana.ChakravalaLink
  GanitaPramana.ChakravalaChoose GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaHistorical

/-- One best step preserves the run invariants. -/
theorem inv_step (n : ℤ) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (s : State) (m : ℤ) (hv : Valid n s)
    (hab : IsCoprime s.a s.b) (hk : s.k ≠ 0) (hkn : s.k ^ 2 < n) (hb : BestIn n s m) :
    Valid n (step n m s) ∧ IsCoprime (step n m s).a (step n m s).b ∧ (step n m s).k ≠ 0 ∧
      (step n m s).k ^ 2 < n := by
  obtain ⟨hm, h2, hb'⟩ := hb
  have hbk := coprime_b_k n _ hv hab
  obtain ⟨h3, h1⟩ := divides_of_coprime n _ _ _ _ hv hbk h2
  have e3 : (step n m s).k * s.k = m ^ 2 - n := Int.ediv_mul_cancel h3
  have hk' : (step n m s).k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e3
    exact hsq m (by linarith)
  have habs : |m ^ 2 - n| = |s.k| * |(step n m s).k| := by
    rw [← e3, abs_mul, mul_comm]
  obtain ⟨e, he, hq⟩ := eform (sub_ne_zero.mpr (hsq m)) habs
  have hBest : ChakravalaHalting.Best n |s.k| m :=
    ⟨hm, fun x hx hd => hb' x hx ((class_iff m s hbk h2 x).mpr ((abs_dvd _ _).mp hd))⟩
  have hkn' : |s.k| ^ 2 < n := by rw [sq_abs]; exact hkn
  have h4 := ChakravalaHalting.c2_of_best n _ _ _ e (abs_pos.mpr hk) (abs_pos.mpr hk') hkn' he hq hBest
  have hk2 : 0 < |s.k| := abs_pos.mpr hk
  refine ⟨step_invariant n _ _ hv hk h1 h2 h3, coprime_step n _ _ hv hk h1 h2, hk', ?_⟩
  rw [← sq_abs]
  nlinarith [mul_pos hk2 hk2]

/-- The prefix up to time N, continued by the deterministic rule. -/
def prefRun (n : ℤ) (X : ℕ → State) (N : ℕ) : ℕ → State
  | 0 => X 0
  | t + 1 => if t < N then X (t + 1) else step n (choose n (prefRun n X N t)) (prefRun n X N t)

/-- Its multipliers. -/
def prefM (n : ℤ) (X : ℕ → State) (M : ℕ → ℤ) (N : ℕ) (t : ℕ) : ℤ :=
  if t < N then M t else choose n (prefRun n X N t)

theorem pref_eq (n : ℤ) (X : ℕ → State) (N : ℕ) : ∀ t, t ≤ N → prefRun n X N t = X t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [prefRun]
    rw [if_pos (show t < N by omega)]

theorem pref_succ (n : ℤ) (X : ℕ → State) (M : ℕ → ℤ) (N : ℕ)
    (hpre : ∀ t, t < N → BestIn n (X t) (M t) ∧ X (t + 1) = step n (M t) (X t)) (t : ℕ) :
    prefRun n X N (t + 1) = step n (prefM n X M N t) (prefRun n X N t) := by
  by_cases ht : t < N
  · simp only [prefRun, prefM]
    rw [if_pos ht, if_pos ht, pref_eq n X N t ht.le]
    exact (hpre t ht).2
  · simp only [prefRun, prefM]
    rw [if_neg ht, if_neg ht]

theorem pref_inv (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ) (N : ℕ)
    (hX0 : X 0 = ⟨1, 0, 1⟩)
    (hpre : ∀ t, t < N → BestIn n (X t) (M t) ∧ X (t + 1) = step n (M t) (X t)) :
    ∀ t, (Valid n (prefRun n X N t) ∧ IsCoprime (prefRun n X N t).a (prefRun n X N t).b ∧
      (prefRun n X N t).k ≠ 0 ∧ (prefRun n X N t).k ^ 2 < n) ∧ BestIn n (prefRun n X N t) (prefM n X M N t) := by
  have hbest : ∀ t, Valid n (prefRun n X N t) → IsCoprime (prefRun n X N t).a (prefRun n X N t).b →
      (prefRun n X N t).k ≠ 0 → BestIn n (prefRun n X N t) (prefM n X M N t) := by
    intro t hv hab hk
    by_cases ht : t < N
    · unfold prefM
      rw [if_pos ht, pref_eq n X N t ht.le]
      exact (hpre t ht).1
    · unfold prefM
      rw [if_neg ht]
      exact choose_best n (by linarith) _ hk (coprime_b_k n _ hv hab)
  intro t
  induction t with
  | zero =>
    have h0 : prefRun n X N 0 = ⟨1, 0, 1⟩ := hX0
    have hi : Valid n (prefRun n X N 0) ∧ IsCoprime (prefRun n X N 0).a (prefRun n X N 0).b ∧
        (prefRun n X N 0).k ≠ 0 ∧ (prefRun n X N 0).k ^ 2 < n := by
      rw [h0]
      exact ⟨by simp [Valid], isCoprime_one_left, by decide, by simpa using hn⟩
    exact ⟨hi, hbest 0 hi.1 hi.2.1 hi.2.2.1⟩
  | succ t ih =>
    obtain ⟨⟨hv, hab, hk, hkn⟩, hb⟩ := ih
    have hi := inv_step n hsq _ _ hv hab hk hkn hb
    rw [← pref_succ n X M N hpre t] at hi
    exact ⟨hi, hbest (t + 1) hi.1 hi.2.1 hi.2.2.1⟩

/-- Every valid finite prefix extends to an admissible run agreeing with it on the prefix. -/
theorem prefix_extends (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (N : ℕ) (hX0 : X 0 = ⟨1, 0, 1⟩)
    (hpre : ∀ t, t < N → BestIn n (X t) (M t) ∧ X (t + 1) = step n (M t) (X t)) :
    ∃ (X' : ℕ → State) (M' : ℕ → ℤ), Admissible n X' M' ∧ (∀ t, t ≤ N → X' t = X t) ∧
      (∀ t, t < N → M' t = M t) := by
  refine ⟨prefRun n X N, prefM n X M N, ⟨hX0, fun t => (pref_inv n hn hsq X M N hX0 hpre t).2,
    fun t => pref_succ n X M N hpre t⟩, pref_eq n X N, fun t ht => ?_⟩
  unfold prefM
  rw [if_pos ht]

/-- The historical theorem for a finite execution: if its first eligible time u lies in the prefix, the
historical value at X u is the fundamental solution. -/
theorem prefix_historical (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State) (M : ℕ → ℤ)
    (N : ℕ) (hX0 : X 0 = ⟨1, 0, 1⟩)
    (hpre : ∀ t, t < N → BestIn n (X t) (M t) ∧ X (t + 1) = step n (M t) (X t))
    (u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) (hel : Eligible (X u).k)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) :
    ∃ h : (shortcutValue n (X u)).1 ^ 2 - n * (shortcutValue n (X u)).2 ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk _ _ h) := by
  obtain ⟨X', M', hX', hagree, -⟩ := prefix_extends n hn hsq X M N hX0 hpre
  have hel' : Eligible (X' u).k := by rw [hagree u huN]; exact hel
  have hfirst' : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X' v).k := by
    intro v hv1 hvu
    rw [hagree v (by omega)]
    exact hfirst v hv1 hvu
  obtain ⟨h, hf⟩ := historical_fundamental n hn hsq X' M' hX' u hu hel' hfirst'
  have hp : shortcutValue n (X u) = ((shortcutValue n (X' u)).1, (shortcutValue n (X' u)).2) := by
    rw [hagree u huN] <;> rfl
  exact fund_of_eq hp h hf

end GanitaPramana.ChakravalaPrefix

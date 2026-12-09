/-
The fuel-free solver agrees with every admissible execution of the historical method.
Author: codebydaksh

Candidate closure module. Imports ChakravalaFuel and ChakravalaTieIndep; changes no existing module.

`solve_universal`: for every admissible run (any tie-breaks) and its first eligible time u, the historical value at
  X u is exactly `historicalSolve n`. Proof: both are fundamental solutions (`historical_fundamental`,
  `solve_correct`), and the fundamental solution is unique (`fund_unique`).
`value_indep`: two admissible runs give the same historical value. The states at the first eligible time need
  not be equivalent (that time can lie inside a tie diamond); only the returned pair is the same.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaFuel
import GanitaPramana.ChakravalaTieIndep

namespace GanitaPramana.ChakravalaSolveSpec
open GanitaPramana.Chakravala GanitaPramana.ChakravalaRuns GanitaPramana.ChakravalaHistorical
  GanitaPramana.ChakravalaHistoricalAlg GanitaPramana.ChakravalaFuel

/-- Every admissible execution of the historical method returns `historicalSolve n`. -/
theorem solve_universal (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (hX : Admissible n X M) (u : ℕ) (hu : 1 ≤ u) (hel : Eligible (X u).k)
    (hfirst : ∀ v, 1 ≤ v → v < u → ¬ Eligible (X v).k) :
    historicalSolve n = some (shortcutValue n (X u)) := by
  obtain ⟨p, hp, h, hf⟩ := solve_correct n hn hsq
  obtain ⟨h', hf'⟩ := historical_fundamental n hn hsq X M hX u hu hel hfirst
  obtain ⟨e1, e2⟩ := fund_unique (by linarith) h h' hf hf'
  rw [hp]
  exact congrArg some (Prod.ext e1 e2)

/-- Two admissible executions return the same historical value. -/
theorem value_indep (n : ℤ) (hn : 1 < n) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) (X : ℕ → State)
    (M : ℕ → ℤ) (Y : ℕ → State) (M' : ℕ → ℤ) (hX : Admissible n X M) (hY : Admissible n Y M')
    (u v : ℕ) (hu : 1 ≤ u) (hel : Eligible (X u).k)
    (hfu : ∀ w, 1 ≤ w → w < u → ¬ Eligible (X w).k) (hv : 1 ≤ v) (hel' : Eligible (Y v).k)
    (hfv : ∀ w, 1 ≤ w → w < v → ¬ Eligible (Y w).k) :
    shortcutValue n (X u) = shortcutValue n (Y v) := by
  have h1 := solve_universal n hn hsq X M hX u hu hel hfu
  have h2 := solve_universal n hn hsq Y M' hY v hv hel' hfv
  rw [h1] at h2
  exact Option.some.inj h2

end GanitaPramana.ChakravalaSolveSpec

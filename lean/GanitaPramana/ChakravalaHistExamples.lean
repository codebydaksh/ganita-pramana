/-
Exact historical examples, checked by kernel evaluation (`decide +kernel`; no `native_decide`).
Author: codebydaksh

Candidate extension. Imports ChakravalaHistoricalAlg; changes no existing module.

For n = 5, 13, 21, 61, with the deterministic program `rawRun` (raw time counts Bhaskara steps from (1, 0, 1)):
  U = first time with k in {+-1, +-2, +-4}; T = first time with k = 1.
  n = 5: U = 1, T = 2;  n = 13: U = 3, T = 6;  n = 21: U = 1, T = 4;  n = 61: U = 2, T = 14.
`hist_n`: `historical n U` returns the least solution; `hist_n_short`: `historical n (U - 1)` returns none, so U is
the exact fuel threshold (as `historical_value` predicts). `raw_n`: k(T) = 1 and k(t) /= 1 for 1 <= t < T;
`elig_n`: k(U) is eligible and k(t) is not for 1 <= t < U.
The continued-fraction counts I (2, 10, 6, 22) are numerical only here; they are not stated in this module.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaHistoricalAlg

namespace GanitaPramana.ChakravalaHistExamples
open GanitaPramana.Chakravala GanitaPramana.ChakravalaProgram GanitaPramana.ChakravalaHistorical
  GanitaPramana.ChakravalaHistoricalAlg

theorem hist_5 : historical 5 1 = some (9, 4) := by decide +kernel

theorem hist_5_short : historical 5 0 = none := by decide +kernel

theorem raw_5 : (rawRun 5 2).k = 1 ∧ ∀ t, t < 1 → (rawRun 5 (t + 1)).k ≠ 1 := by decide +kernel

theorem elig_5 : Eligible (rawRun 5 1).k ∧ ∀ t, t < 0 → ¬ Eligible (rawRun 5 (t + 1)).k := by
  decide +kernel

theorem check_5 : (9 : ℤ) ^ 2 - 5 * 4 ^ 2 = 1 := by norm_num

theorem hist_13 : historical 13 3 = some (649, 180) := by decide +kernel

theorem hist_13_short : historical 13 2 = none := by decide +kernel

theorem raw_13 : (rawRun 13 6).k = 1 ∧ ∀ t, t < 5 → (rawRun 13 (t + 1)).k ≠ 1 := by decide +kernel

theorem elig_13 : Eligible (rawRun 13 3).k ∧ ∀ t, t < 2 → ¬ Eligible (rawRun 13 (t + 1)).k := by
  decide +kernel

theorem check_13 : (649 : ℤ) ^ 2 - 13 * 180 ^ 2 = 1 := by norm_num

theorem hist_21 : historical 21 1 = some (55, 12) := by decide +kernel

theorem hist_21_short : historical 21 0 = none := by decide +kernel

theorem raw_21 : (rawRun 21 4).k = 1 ∧ ∀ t, t < 3 → (rawRun 21 (t + 1)).k ≠ 1 := by decide +kernel

theorem elig_21 : Eligible (rawRun 21 1).k ∧ ∀ t, t < 0 → ¬ Eligible (rawRun 21 (t + 1)).k := by
  decide +kernel

theorem check_21 : (55 : ℤ) ^ 2 - 21 * 12 ^ 2 = 1 := by norm_num

theorem hist_61 : historical 61 2 = some (1766319049, 226153980) := by decide +kernel

theorem hist_61_short : historical 61 1 = none := by decide +kernel

theorem raw_61 : (rawRun 61 14).k = 1 ∧ ∀ t, t < 13 → (rawRun 61 (t + 1)).k ≠ 1 := by decide +kernel

theorem elig_61 : Eligible (rawRun 61 2).k ∧ ∀ t, t < 1 → ¬ Eligible (rawRun 61 (t + 1)).k := by
  decide +kernel

theorem check_61 : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by norm_num

end GanitaPramana.ChakravalaHistExamples

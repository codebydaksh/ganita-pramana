/-
Interface regressions for `historicalSolve`, checked by kernel evaluation (`decide +kernel`).
Author: codebydaksh

Candidate test module. Imports ChakravalaFuel; changes no existing module.

These are fixed-input regressions of the executable interface, not a substitute for `solve_correct`.
Valid inputs return the least solution of x^2 - n y^2 = 1; invalid inputs (n <= 1 or a perfect square) return none.
Added 2026-12-09; not yet compiled.
-/
import GanitaPramana.ChakravalaFuel

namespace GanitaPramana.ChakravalaSolveTests
open GanitaPramana.ChakravalaFuel

theorem solve_2 : historicalSolve 2 = some (3, 2) := by decide +kernel
theorem solve_5 : historicalSolve 5 = some (9, 4) := by decide +kernel
theorem solve_13 : historicalSolve 13 = some (649, 180) := by decide +kernel
theorem solve_21 : historicalSolve 21 = some (55, 12) := by decide +kernel
theorem solve_61 : historicalSolve 61 = some (1766319049, 226153980) := by decide +kernel

theorem solve_neg5 : historicalSolve (-5) = none := by decide +kernel
theorem solve_0 : historicalSolve 0 = none := by decide +kernel
theorem solve_1 : historicalSolve 1 = none := by decide +kernel
theorem solve_4 : historicalSolve 4 = none := by decide +kernel
theorem solve_9 : historicalSolve 9 = none := by decide +kernel
theorem solve_25 : historicalSolve 25 = none := by decide +kernel

end GanitaPramana.ChakravalaSolveTests

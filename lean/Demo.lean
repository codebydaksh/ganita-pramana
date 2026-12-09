import GanitaPramana
-- Compiled evaluation of the executable interface (not a proof; the proofs are solve_correct and ChakravalaSolveTests).
#eval GanitaPramana.ChakravalaFuel.historicalSolve 61
#eval GanitaPramana.ChakravalaFuel.historicalSolve 25
#eval (List.range 20).map (fun i => (i, GanitaPramana.ChakravalaFuel.historicalSolve (i : ℤ)))

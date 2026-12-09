/-
Comprehensive axiom audit of the historical-chakravala extension (all theorem declarations).
Author: codebydaksh
Expected: every line lists only propext, Classical.choice, Quot.sound, or no axioms.
-/
import GanitaPramana

-- ChakravalaRuns: 12 theorems
#print axioms GanitaPramana.ChakravalaRuns.rawRun_admissible
#print axioms GanitaPramana.ChakravalaRuns.sums_pos
#print axioms GanitaPramana.ChakravalaRuns.sum_lt
#print axioms GanitaPramana.ChakravalaRuns.stage_vec_inj
#print axioms GanitaPramana.ChakravalaRuns.rep_unique
#print axioms GanitaPramana.ChakravalaRuns.run_visit
#print axioms GanitaPramana.ChakravalaRuns.Q_one_of_norm
#print axioms GanitaPramana.ChakravalaRuns.run_first_cf
#print axioms GanitaPramana.ChakravalaRuns.run_answer
#print axioms GanitaPramana.ChakravalaRuns.runs_agree
#print axioms GanitaPramana.ChakravalaRuns.isFund_congr
#print axioms GanitaPramana.ChakravalaRuns.run_fundamental

-- ChakravalaSteps: 3 theorems
#print axioms GanitaPramana.ChakravalaSteps.skipCount_le
#print axioms GanitaPramana.ChakravalaSteps.stage_count
#print axioms GanitaPramana.ChakravalaSteps.run_count

-- ChakravalaShortcut: 9 theorems
#print axioms GanitaPramana.ChakravalaShortcut.p1_mono
#print axioms GanitaPramana.ChakravalaShortcut.p1_ge_one
#print axioms GanitaPramana.ChakravalaShortcut.q1_ge_one
#print axioms GanitaPramana.ChakravalaShortcut.skipCount_mono
#print axioms GanitaPramana.ChakravalaShortcut.square_core
#print axioms GanitaPramana.ChakravalaShortcut.shortcut_square
#print axioms GanitaPramana.ChakravalaShortcut.shortcut_neg_one
#print axioms GanitaPramana.ChakravalaShortcut.shortcut_two
#print axioms GanitaPramana.ChakravalaShortcut.shortcut_four_even

-- ChakravalaVisit: 4 theorems
#print axioms GanitaPramana.ChakravalaVisit.skip_ineq
#print axioms GanitaPramana.ChakravalaVisit.run_visit2
#print axioms GanitaPramana.ChakravalaVisit.q4_not_skippable
#print axioms GanitaPramana.ChakravalaVisit.run_visit_q4

-- ChakravalaNormFour: 8 theorems
#print axioms GanitaPramana.ChakravalaNormFour.unit_one
#print axioms GanitaPramana.ChakravalaNormFour.sq_form4
#print axioms GanitaPramana.ChakravalaNormFour.neg_four
#print axioms GanitaPramana.ChakravalaNormFour.concave4
#print axioms GanitaPramana.ChakravalaNormFour.gamma_gt4
#print axioms GanitaPramana.ChakravalaNormFour.small_n
#print axioms GanitaPramana.ChakravalaNormFour.descent4
#print axioms GanitaPramana.ChakravalaNormFour.norm4_convergent

-- ChakravalaOddFour: 20 theorems
#print axioms GanitaPramana.ChakravalaOddFour.not_two_dvd_one
#print axioms GanitaPramana.ChakravalaOddFour.n_odd
#print axioms GanitaPramana.ChakravalaOddFour.opp_parity
#print axioms GanitaPramana.ChakravalaOddFour.psi_odd
#print axioms GanitaPramana.ChakravalaOddFour.odd_coprime
#print axioms GanitaPramana.ChakravalaOddFour.cube_plus
#print axioms GanitaPramana.ChakravalaOddFour.cube_minus
#print axioms GanitaPramana.ChakravalaOddFour.square_of_neg
#print axioms GanitaPramana.ChakravalaOddFour.lt_of_sq_diff
#print axioms GanitaPramana.ChakravalaOddFour.lt_of_mul_self_lt
#print axioms GanitaPramana.ChakravalaOddFour.psi_plus
#print axioms GanitaPramana.ChakravalaOddFour.psi_minus
#print axioms GanitaPramana.ChakravalaOddFour.eq_of_lt_sq
#print axioms GanitaPramana.ChakravalaOddFour.eq_of_lt_cube
#print axioms GanitaPramana.ChakravalaOddFour.setup
#print axioms GanitaPramana.ChakravalaOddFour.shortcut_odd4_plus
#print axioms GanitaPramana.ChakravalaOddFour.minus_chain
#print axioms GanitaPramana.ChakravalaOddFour.shortcut_odd4_minus
#print axioms GanitaPramana.ChakravalaOddFour.not_sq_61
#print axioms GanitaPramana.ChakravalaOddFour.bhaskara61

-- ChakravalaSmall: 15 theorems
#print axioms GanitaPramana.ChakravalaSmall.choice_bound
#print axioms GanitaPramana.ChakravalaSmall.sq_pin
#print axioms GanitaPramana.ChakravalaSmall.odd4_mod8
#print axioms GanitaPramana.ChakravalaSmall.small_list
#print axioms GanitaPramana.ChakravalaSmall.not_sq61
#print axioms GanitaPramana.ChakravalaSmall.reach61
#print axioms GanitaPramana.ChakravalaSmall.bhaskara61_all
#print axioms GanitaPramana.ChakravalaSmall.not_sq21
#print axioms GanitaPramana.ChakravalaSmall.reach21
#print axioms GanitaPramana.ChakravalaSmall.small21
#print axioms GanitaPramana.ChakravalaSmall.not_sq13
#print axioms GanitaPramana.ChakravalaSmall.reach13
#print axioms GanitaPramana.ChakravalaSmall.small13
#print axioms GanitaPramana.ChakravalaSmall.not_sq5
#print axioms GanitaPramana.ChakravalaSmall.small5

-- ChakravalaHistorical: 13 theorems
#print axioms GanitaPramana.ChakravalaHistorical.sv_one
#print axioms GanitaPramana.ChakravalaHistorical.sv_plus
#print axioms GanitaPramana.ChakravalaHistorical.sv_minus
#print axioms GanitaPramana.ChakravalaHistorical.sv_square
#print axioms GanitaPramana.ChakravalaHistorical.fund_of_eq
#print axioms GanitaPramana.ChakravalaHistorical.odd_split
#print axioms GanitaPramana.ChakravalaHistorical.b_odd
#print axioms GanitaPramana.ChakravalaHistorical.formula_plus
#print axioms GanitaPramana.ChakravalaHistorical.formula_minus
#print axioms GanitaPramana.ChakravalaHistorical.odd_branch
#print axioms GanitaPramana.ChakravalaHistorical.historical_fundamental
#print axioms GanitaPramana.ChakravalaHistorical.first_eligible
#print axioms GanitaPramana.ChakravalaHistorical.historical_run

-- ChakravalaHistoricalAlg: 10 theorems
#print axioms GanitaPramana.ChakravalaHistoricalAlg.loop_eq
#print axioms GanitaPramana.ChakravalaHistoricalAlg.histScan_some
#print axioms GanitaPramana.ChakravalaHistoricalAlg.histScan_reach
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical_correct
#print axioms GanitaPramana.ChakravalaHistoricalAlg.first_unique
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical_value
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical_terminates
#print axioms GanitaPramana.ChakravalaHistoricalAlg.fund_unique
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical_agrees
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical_saves

-- ChakravalaPrefix: 6 theorems
#print axioms GanitaPramana.ChakravalaPrefix.inv_step
#print axioms GanitaPramana.ChakravalaPrefix.pref_eq
#print axioms GanitaPramana.ChakravalaPrefix.pref_succ
#print axioms GanitaPramana.ChakravalaPrefix.pref_inv
#print axioms GanitaPramana.ChakravalaPrefix.prefix_extends
#print axioms GanitaPramana.ChakravalaPrefix.prefix_historical

-- ChakravalaFuel: 17 theorems
#print axioms GanitaPramana.ChakravalaFuel.toNat_cast1
#print axioms GanitaPramana.ChakravalaFuel.toNat_cast2
#print axioms GanitaPramana.ChakravalaFuel.box_card
#print axioms GanitaPramana.ChakravalaFuel.fuel_eq
#print axioms GanitaPramana.ChakravalaFuel.raw_pm1_bound
#print axioms GanitaPramana.ChakravalaFuel.raw_one_bound
#print axioms GanitaPramana.ChakravalaFuel.first_le_fuel
#print axioms GanitaPramana.ChakravalaFuel.histFuel_eq
#print axioms GanitaPramana.ChakravalaFuel.first_le_histFuel
#print axioms GanitaPramana.ChakravalaFuel.adm_pm1_bound
#print axioms GanitaPramana.ChakravalaFuel.adm_first_le_histFuel
#print axioms GanitaPramana.ChakravalaFuel.historical_total_hist
#print axioms GanitaPramana.ChakravalaFuel.isqrt_sq
#print axioms GanitaPramana.ChakravalaFuel.solve_correct
#print axioms GanitaPramana.ChakravalaFuel.solve_none_small
#print axioms GanitaPramana.ChakravalaFuel.solve_none_square
#print axioms GanitaPramana.ChakravalaFuel.historical_total

-- ChakravalaHistExamples: 20 theorems
#print axioms GanitaPramana.ChakravalaHistExamples.hist_5
#print axioms GanitaPramana.ChakravalaHistExamples.hist_5_short
#print axioms GanitaPramana.ChakravalaHistExamples.raw_5
#print axioms GanitaPramana.ChakravalaHistExamples.elig_5
#print axioms GanitaPramana.ChakravalaHistExamples.check_5
#print axioms GanitaPramana.ChakravalaHistExamples.hist_13
#print axioms GanitaPramana.ChakravalaHistExamples.hist_13_short
#print axioms GanitaPramana.ChakravalaHistExamples.raw_13
#print axioms GanitaPramana.ChakravalaHistExamples.elig_13
#print axioms GanitaPramana.ChakravalaHistExamples.check_13
#print axioms GanitaPramana.ChakravalaHistExamples.hist_21
#print axioms GanitaPramana.ChakravalaHistExamples.hist_21_short
#print axioms GanitaPramana.ChakravalaHistExamples.raw_21
#print axioms GanitaPramana.ChakravalaHistExamples.elig_21
#print axioms GanitaPramana.ChakravalaHistExamples.check_21
#print axioms GanitaPramana.ChakravalaHistExamples.hist_61
#print axioms GanitaPramana.ChakravalaHistExamples.hist_61_short
#print axioms GanitaPramana.ChakravalaHistExamples.raw_61
#print axioms GanitaPramana.ChakravalaHistExamples.elig_61
#print axioms GanitaPramana.ChakravalaHistExamples.check_61

-- ChakravalaTieLocal: 13 theorems
#print axioms GanitaPramana.ChakravalaTieLocal.between_lt
#print axioms GanitaPramana.ChakravalaTieLocal.distinct_best
#print axioms GanitaPramana.ChakravalaTieLocal.tie_two
#print axioms GanitaPramana.ChakravalaTieLocal.tie_four
#print axioms GanitaPramana.ChakravalaTieLocal.d1_arith
#print axioms GanitaPramana.ChakravalaTieLocal.no_sq_mod5
#print axioms GanitaPramana.ChakravalaTieLocal.five_contra
#print axioms GanitaPramana.ChakravalaTieLocal.five_state
#print axioms GanitaPramana.ChakravalaTieLocal.tie_lt
#print axioms GanitaPramana.ChakravalaTieLocal.forced
#print axioms GanitaPramana.ChakravalaTieLocal.diamond_coords
#print axioms GanitaPramana.ChakravalaTieLocal.diamond_state
#print axioms GanitaPramana.ChakravalaTieLocal.diamond_run

-- ChakravalaTieIndep: 19 theorems
#print axioms GanitaPramana.ChakravalaTieIndep.equiv_refl
#print axioms GanitaPramana.ChakravalaTieIndep.equiv_trans
#print axioms GanitaPramana.ChakravalaTieIndep.dvd_equiv
#print axioms GanitaPramana.ChakravalaTieIndep.best_equiv
#print axioms GanitaPramana.ChakravalaTieIndep.step_equiv
#print axioms GanitaPramana.ChakravalaTieIndep.step_equiv_best
#print axioms GanitaPramana.ChakravalaTieIndep.j_all
#print axioms GanitaPramana.ChakravalaTieIndep.abs_k_eq
#print axioms GanitaPramana.ChakravalaTieIndep.unit_k_eq
#print axioms GanitaPramana.ChakravalaTieIndep.elig_abs
#print axioms GanitaPramana.ChakravalaTieIndep.elig_eq
#print axioms GanitaPramana.ChakravalaTieIndep.one_eq
#print axioms GanitaPramana.ChakravalaTieIndep.first_elig_eq
#print axioms GanitaPramana.ChakravalaTieIndep.first_one_eq
#print axioms GanitaPramana.ChakravalaTieIndep.common_times
#print axioms GanitaPramana.ChakravalaTieIndep.univ_5
#print axioms GanitaPramana.ChakravalaTieIndep.univ_13
#print axioms GanitaPramana.ChakravalaTieIndep.univ_21
#print axioms GanitaPramana.ChakravalaTieIndep.univ_61

-- ChakravalaSolveSpec: 2 theorems
#print axioms GanitaPramana.ChakravalaSolveSpec.solve_universal
#print axioms GanitaPramana.ChakravalaSolveSpec.value_indep

-- ChakravalaSolveTests: 11 theorems
#print axioms GanitaPramana.ChakravalaSolveTests.solve_2
#print axioms GanitaPramana.ChakravalaSolveTests.solve_5
#print axioms GanitaPramana.ChakravalaSolveTests.solve_13
#print axioms GanitaPramana.ChakravalaSolveTests.solve_21
#print axioms GanitaPramana.ChakravalaSolveTests.solve_61
#print axioms GanitaPramana.ChakravalaSolveTests.solve_neg5
#print axioms GanitaPramana.ChakravalaSolveTests.solve_0
#print axioms GanitaPramana.ChakravalaSolveTests.solve_1
#print axioms GanitaPramana.ChakravalaSolveTests.solve_4
#print axioms GanitaPramana.ChakravalaSolveTests.solve_9
#print axioms GanitaPramana.ChakravalaSolveTests.solve_25

-- Executable definitions
#print axioms GanitaPramana.ChakravalaHistorical.shortcutValue
#print axioms GanitaPramana.ChakravalaHistoricalAlg.histLoop
#print axioms GanitaPramana.ChakravalaHistoricalAlg.historical
#print axioms GanitaPramana.ChakravalaFuel.histFuel
#print axioms GanitaPramana.ChakravalaFuel.historicalSolve

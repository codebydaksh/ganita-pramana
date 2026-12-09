// Author: codebydaksh. Audit the exact expected historical extension declarations.
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const expected = [
  "GanitaPramana.ChakravalaRuns.rawRun_admissible",
  "GanitaPramana.ChakravalaRuns.sums_pos",
  "GanitaPramana.ChakravalaRuns.sum_lt",
  "GanitaPramana.ChakravalaRuns.stage_vec_inj",
  "GanitaPramana.ChakravalaRuns.rep_unique",
  "GanitaPramana.ChakravalaRuns.run_visit",
  "GanitaPramana.ChakravalaRuns.Q_one_of_norm",
  "GanitaPramana.ChakravalaRuns.run_first_cf",
  "GanitaPramana.ChakravalaRuns.run_answer",
  "GanitaPramana.ChakravalaRuns.runs_agree",
  "GanitaPramana.ChakravalaRuns.isFund_congr",
  "GanitaPramana.ChakravalaRuns.run_fundamental",
  "GanitaPramana.ChakravalaSteps.skipCount_le",
  "GanitaPramana.ChakravalaSteps.stage_count",
  "GanitaPramana.ChakravalaSteps.run_count",
  "GanitaPramana.ChakravalaShortcut.p1_mono",
  "GanitaPramana.ChakravalaShortcut.p1_ge_one",
  "GanitaPramana.ChakravalaShortcut.q1_ge_one",
  "GanitaPramana.ChakravalaShortcut.skipCount_mono",
  "GanitaPramana.ChakravalaShortcut.square_core",
  "GanitaPramana.ChakravalaShortcut.shortcut_square",
  "GanitaPramana.ChakravalaShortcut.shortcut_neg_one",
  "GanitaPramana.ChakravalaShortcut.shortcut_two",
  "GanitaPramana.ChakravalaShortcut.shortcut_four_even",
  "GanitaPramana.ChakravalaVisit.skip_ineq",
  "GanitaPramana.ChakravalaVisit.run_visit2",
  "GanitaPramana.ChakravalaVisit.q4_not_skippable",
  "GanitaPramana.ChakravalaVisit.run_visit_q4",
  "GanitaPramana.ChakravalaNormFour.unit_one",
  "GanitaPramana.ChakravalaNormFour.sq_form4",
  "GanitaPramana.ChakravalaNormFour.neg_four",
  "GanitaPramana.ChakravalaNormFour.concave4",
  "GanitaPramana.ChakravalaNormFour.gamma_gt4",
  "GanitaPramana.ChakravalaNormFour.small_n",
  "GanitaPramana.ChakravalaNormFour.descent4",
  "GanitaPramana.ChakravalaNormFour.norm4_convergent",
  "GanitaPramana.ChakravalaOddFour.not_two_dvd_one",
  "GanitaPramana.ChakravalaOddFour.n_odd",
  "GanitaPramana.ChakravalaOddFour.opp_parity",
  "GanitaPramana.ChakravalaOddFour.psi_odd",
  "GanitaPramana.ChakravalaOddFour.odd_coprime",
  "GanitaPramana.ChakravalaOddFour.cube_plus",
  "GanitaPramana.ChakravalaOddFour.cube_minus",
  "GanitaPramana.ChakravalaOddFour.square_of_neg",
  "GanitaPramana.ChakravalaOddFour.lt_of_sq_diff",
  "GanitaPramana.ChakravalaOddFour.lt_of_mul_self_lt",
  "GanitaPramana.ChakravalaOddFour.psi_plus",
  "GanitaPramana.ChakravalaOddFour.psi_minus",
  "GanitaPramana.ChakravalaOddFour.eq_of_lt_sq",
  "GanitaPramana.ChakravalaOddFour.eq_of_lt_cube",
  "GanitaPramana.ChakravalaOddFour.setup",
  "GanitaPramana.ChakravalaOddFour.shortcut_odd4_plus",
  "GanitaPramana.ChakravalaOddFour.minus_chain",
  "GanitaPramana.ChakravalaOddFour.shortcut_odd4_minus",
  "GanitaPramana.ChakravalaOddFour.not_sq_61",
  "GanitaPramana.ChakravalaOddFour.bhaskara61",
  "GanitaPramana.ChakravalaSmall.choice_bound",
  "GanitaPramana.ChakravalaSmall.sq_pin",
  "GanitaPramana.ChakravalaSmall.odd4_mod8",
  "GanitaPramana.ChakravalaSmall.small_list",
  "GanitaPramana.ChakravalaSmall.not_sq61",
  "GanitaPramana.ChakravalaSmall.reach61",
  "GanitaPramana.ChakravalaSmall.bhaskara61_all",
  "GanitaPramana.ChakravalaSmall.not_sq21",
  "GanitaPramana.ChakravalaSmall.reach21",
  "GanitaPramana.ChakravalaSmall.small21",
  "GanitaPramana.ChakravalaSmall.not_sq13",
  "GanitaPramana.ChakravalaSmall.reach13",
  "GanitaPramana.ChakravalaSmall.small13",
  "GanitaPramana.ChakravalaSmall.not_sq5",
  "GanitaPramana.ChakravalaSmall.small5",
  "GanitaPramana.ChakravalaHistorical.sv_one",
  "GanitaPramana.ChakravalaHistorical.sv_plus",
  "GanitaPramana.ChakravalaHistorical.sv_minus",
  "GanitaPramana.ChakravalaHistorical.sv_square",
  "GanitaPramana.ChakravalaHistorical.fund_of_eq",
  "GanitaPramana.ChakravalaHistorical.odd_split",
  "GanitaPramana.ChakravalaHistorical.b_odd",
  "GanitaPramana.ChakravalaHistorical.formula_plus",
  "GanitaPramana.ChakravalaHistorical.formula_minus",
  "GanitaPramana.ChakravalaHistorical.odd_branch",
  "GanitaPramana.ChakravalaHistorical.historical_fundamental",
  "GanitaPramana.ChakravalaHistorical.first_eligible",
  "GanitaPramana.ChakravalaHistorical.historical_run",
  "GanitaPramana.ChakravalaHistoricalAlg.loop_eq",
  "GanitaPramana.ChakravalaHistoricalAlg.histScan_some",
  "GanitaPramana.ChakravalaHistoricalAlg.histScan_reach",
  "GanitaPramana.ChakravalaHistoricalAlg.historical_correct",
  "GanitaPramana.ChakravalaHistoricalAlg.first_unique",
  "GanitaPramana.ChakravalaHistoricalAlg.historical_value",
  "GanitaPramana.ChakravalaHistoricalAlg.historical_terminates",
  "GanitaPramana.ChakravalaHistoricalAlg.fund_unique",
  "GanitaPramana.ChakravalaHistoricalAlg.historical_agrees",
  "GanitaPramana.ChakravalaHistoricalAlg.historical_saves",
  "GanitaPramana.ChakravalaPrefix.inv_step",
  "GanitaPramana.ChakravalaPrefix.pref_eq",
  "GanitaPramana.ChakravalaPrefix.pref_succ",
  "GanitaPramana.ChakravalaPrefix.pref_inv",
  "GanitaPramana.ChakravalaPrefix.prefix_extends",
  "GanitaPramana.ChakravalaPrefix.prefix_historical",
  "GanitaPramana.ChakravalaFuel.toNat_cast1",
  "GanitaPramana.ChakravalaFuel.toNat_cast2",
  "GanitaPramana.ChakravalaFuel.box_card",
  "GanitaPramana.ChakravalaFuel.fuel_eq",
  "GanitaPramana.ChakravalaFuel.raw_pm1_bound",
  "GanitaPramana.ChakravalaFuel.raw_one_bound",
  "GanitaPramana.ChakravalaFuel.first_le_fuel",
  "GanitaPramana.ChakravalaFuel.histFuel_eq",
  "GanitaPramana.ChakravalaFuel.first_le_histFuel",
  "GanitaPramana.ChakravalaFuel.adm_pm1_bound",
  "GanitaPramana.ChakravalaFuel.adm_first_le_histFuel",
  "GanitaPramana.ChakravalaFuel.historical_total_hist",
  "GanitaPramana.ChakravalaFuel.isqrt_sq",
  "GanitaPramana.ChakravalaFuel.solve_correct",
  "GanitaPramana.ChakravalaFuel.solve_none_small",
  "GanitaPramana.ChakravalaFuel.solve_none_square",
  "GanitaPramana.ChakravalaFuel.historical_total",
  "GanitaPramana.ChakravalaHistExamples.hist_5",
  "GanitaPramana.ChakravalaHistExamples.hist_5_short",
  "GanitaPramana.ChakravalaHistExamples.raw_5",
  "GanitaPramana.ChakravalaHistExamples.elig_5",
  "GanitaPramana.ChakravalaHistExamples.check_5",
  "GanitaPramana.ChakravalaHistExamples.hist_13",
  "GanitaPramana.ChakravalaHistExamples.hist_13_short",
  "GanitaPramana.ChakravalaHistExamples.raw_13",
  "GanitaPramana.ChakravalaHistExamples.elig_13",
  "GanitaPramana.ChakravalaHistExamples.check_13",
  "GanitaPramana.ChakravalaHistExamples.hist_21",
  "GanitaPramana.ChakravalaHistExamples.hist_21_short",
  "GanitaPramana.ChakravalaHistExamples.raw_21",
  "GanitaPramana.ChakravalaHistExamples.elig_21",
  "GanitaPramana.ChakravalaHistExamples.check_21",
  "GanitaPramana.ChakravalaHistExamples.hist_61",
  "GanitaPramana.ChakravalaHistExamples.hist_61_short",
  "GanitaPramana.ChakravalaHistExamples.raw_61",
  "GanitaPramana.ChakravalaHistExamples.elig_61",
  "GanitaPramana.ChakravalaHistExamples.check_61",
  "GanitaPramana.ChakravalaTieLocal.between_lt",
  "GanitaPramana.ChakravalaTieLocal.distinct_best",
  "GanitaPramana.ChakravalaTieLocal.tie_two",
  "GanitaPramana.ChakravalaTieLocal.tie_four",
  "GanitaPramana.ChakravalaTieLocal.d1_arith",
  "GanitaPramana.ChakravalaTieLocal.no_sq_mod5",
  "GanitaPramana.ChakravalaTieLocal.five_contra",
  "GanitaPramana.ChakravalaTieLocal.five_state",
  "GanitaPramana.ChakravalaTieLocal.tie_lt",
  "GanitaPramana.ChakravalaTieLocal.forced",
  "GanitaPramana.ChakravalaTieLocal.diamond_coords",
  "GanitaPramana.ChakravalaTieLocal.diamond_state",
  "GanitaPramana.ChakravalaTieLocal.diamond_run",
  "GanitaPramana.ChakravalaTieIndep.equiv_refl",
  "GanitaPramana.ChakravalaTieIndep.equiv_trans",
  "GanitaPramana.ChakravalaTieIndep.dvd_equiv",
  "GanitaPramana.ChakravalaTieIndep.best_equiv",
  "GanitaPramana.ChakravalaTieIndep.step_equiv",
  "GanitaPramana.ChakravalaTieIndep.step_equiv_best",
  "GanitaPramana.ChakravalaTieIndep.j_all",
  "GanitaPramana.ChakravalaTieIndep.abs_k_eq",
  "GanitaPramana.ChakravalaTieIndep.unit_k_eq",
  "GanitaPramana.ChakravalaTieIndep.elig_abs",
  "GanitaPramana.ChakravalaTieIndep.elig_eq",
  "GanitaPramana.ChakravalaTieIndep.one_eq",
  "GanitaPramana.ChakravalaTieIndep.first_elig_eq",
  "GanitaPramana.ChakravalaTieIndep.first_one_eq",
  "GanitaPramana.ChakravalaTieIndep.common_times",
  "GanitaPramana.ChakravalaTieIndep.univ_5",
  "GanitaPramana.ChakravalaTieIndep.univ_13",
  "GanitaPramana.ChakravalaTieIndep.univ_21",
  "GanitaPramana.ChakravalaTieIndep.univ_61",
  "GanitaPramana.ChakravalaSolveSpec.solve_universal",
  "GanitaPramana.ChakravalaSolveSpec.value_indep",
  "GanitaPramana.ChakravalaSolveTests.solve_2",
  "GanitaPramana.ChakravalaSolveTests.solve_5",
  "GanitaPramana.ChakravalaSolveTests.solve_13",
  "GanitaPramana.ChakravalaSolveTests.solve_21",
  "GanitaPramana.ChakravalaSolveTests.solve_61",
  "GanitaPramana.ChakravalaSolveTests.solve_neg5",
  "GanitaPramana.ChakravalaSolveTests.solve_0",
  "GanitaPramana.ChakravalaSolveTests.solve_1",
  "GanitaPramana.ChakravalaSolveTests.solve_4",
  "GanitaPramana.ChakravalaSolveTests.solve_9",
  "GanitaPramana.ChakravalaSolveTests.solve_25",
  "GanitaPramana.ChakravalaHistorical.shortcutValue",
  "GanitaPramana.ChakravalaHistoricalAlg.histLoop",
  "GanitaPramana.ChakravalaHistoricalAlg.historical",
  "GanitaPramana.ChakravalaFuel.histFuel",
  "GanitaPramana.ChakravalaFuel.historicalSolve"
];
const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
function verify(output) {
  const seen = new Set();
  const re = /^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$/gm;
  for (const m of output.matchAll(re)) {
    const [, name, axioms] = m;
    assert(expected.includes(name), `Unexpected declaration: ${name}`);
    assert(!seen.has(name), `Duplicate audit result: ${name}`);
    seen.add(name);
    if (axioms !== undefined && axioms.trim() !== '') {
      for (const axiom of axioms.split(',').map(x => x.trim())) {
        assert(allowed.has(axiom), `Unapproved axiom for ${name}: ${axiom}`);
      }
    }
  }
  assert.equal(seen.size, expected.length, `Missing declarations: ${expected.filter(n => !seen.has(n)).join(', ')}`);
  // Reject any malformed/additional audit line, even if all expected lines parsed.
  const remaining = output.replace(re, '');
  assert(!/depends on axioms|does not depend on any axioms/.test(remaining), 'Unparsed axiom output');
  assert(!/\b(?:sorryAx|ofReduceBool|ofReduceNat)\b/.test(output), 'Forbidden axiom');
  return seen.size;
}
if (process.argv[2] === '--self-test') {
  const good = expected.map(n => `'${n}' depends on axioms: [propext, Classical.choice, Quot.sound]`).join('\n');
  assert.equal(verify(good), 187);
  assert.equal(verify(good.replace('[propext, Classical.choice, Quot.sound]', '[propext,\n Quot.sound]')), 187);
  assert.equal(verify(good.replace('depends on axioms: [propext, Classical.choice, Quot.sound]', 'does not depend on any axioms')), 187);
  assert.throws(() => verify(good.replace('Quot.sound', 'customAxiom')));
  assert.throws(() => verify(good.split('\n').slice(1).join('\n')));
  assert.throws(() => verify(good + '\n' + good.split('\n')[0]));
  assert.throws(() => verify(good + "\n'other' depends on axioms: [propext]"));
  assert.throws(() => verify(good + "\n'other' depends on axioms: ???"));
  console.log('Axiom parser self-test: 8/8 passed');
} else if (process.argv[2] === '--check-log') {
  assert.equal(process.argv.length, 4);
  const bytes = readFileSync(process.argv[3]);
  const output = bytes[0] === 255 && bytes[1] === 254 ? bytes.toString('utf16le').slice(1) : bytes.toString('utf8').replace(/^\uFEFF/, '');
  console.log(`SUCCESS: ${verify(output)} expected declarations in recorded log.`);
} else {
  assert.equal(process.argv.length, 2, 'Usage: node tools/verify-extension-axioms.mjs [--self-test | --check-log FILE]');
  const input = 'import GanitaPramana\n' + expected.map(n => '#print axioms ' + n).join('\n') + '\n';
  const result = spawnSync(process.platform === 'win32' ? 'lake.exe' : 'lake', ['env', 'lean', '--stdin'], {
    cwd: fileURLToPath(new URL('../lean/', import.meta.url)), input, encoding: 'utf8', maxBuffer: 4 * 1024 * 1024
  });
  process.stdout.write(result.stdout || '');
  process.stderr.write(result.stderr || '');
  if (result.error) throw result.error;
  assert.equal(result.status, 0, `Lean audit failed (status ${result.status}, signal ${result.signal})`);
  const count = verify(result.stdout || '');
  console.log(`SUCCESS: ${count} expected declarations; no unapproved axioms.`);
}

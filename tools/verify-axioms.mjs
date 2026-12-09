// Author: codebydaksh. Audit the exact expected public declarations.
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';

const expected = [
  "GanitaPramana.PellFundamental.chakravala_fundamental",
  "GanitaPramana.PellFundamental.chak_more_fuel",
  "GanitaPramana.PellMin.chakravala_least",
  "GanitaPramana.ChakravalaCF.chakravala_first_cf",
  "GanitaPramana.ChakravalaNontrivial.chakravala_solves",
  "GanitaPramana.ChakravalaProgramAll.chakravala_halts_all",
  "GanitaPramana.Pandiagonal384.count_384",
  "GanitaPramana.PellCF.norm_identity",
  "GanitaPramana.ChakravalaRuns.rawRun_admissible",
  "GanitaPramana.ChakravalaRuns.rep_unique",
  "GanitaPramana.ChakravalaRuns.run_visit",
  "GanitaPramana.ChakravalaRuns.run_first_cf",
  "GanitaPramana.ChakravalaRuns.run_answer",
  "GanitaPramana.ChakravalaRuns.runs_agree",
  "GanitaPramana.ChakravalaRuns.run_fundamental",
  "GanitaPramana.ChakravalaSteps.stage_count",
  "GanitaPramana.ChakravalaSteps.run_count"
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
  assert(!/\b(?:sorryAx|ofReduceBool)\b/.test(output), 'Forbidden axiom');
  return seen.size;
}
if (process.argv[2] === '--self-test') {
  const good = expected.map(n => `'${n}' depends on axioms: [propext, Classical.choice, Quot.sound]`).join('\n');
  assert.equal(verify(good), 17);
  assert.equal(verify(good.replace('[propext, Classical.choice, Quot.sound]', '[propext,\n Quot.sound]')), 17);
  assert.equal(verify(good.replace('depends on axioms: [propext, Classical.choice, Quot.sound]', 'does not depend on any axioms')), 17);
  assert.throws(() => verify(good.replace('Quot.sound', 'customAxiom')));
  assert.throws(() => verify(good.split('\n').slice(1).join('\n')));
  assert.throws(() => verify(good + '\n' + good.split('\n')[0]));
  assert.throws(() => verify(good + "\n'other' depends on axioms: [propext]"));
  assert.throws(() => verify(good + "\n'other' depends on axioms: ???"));
  console.log('Axiom parser self-test: 8/8 passed');
} else {
  assert.equal(process.argv.length, 2, 'Usage: node tools/verify-axioms.mjs [--self-test]');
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

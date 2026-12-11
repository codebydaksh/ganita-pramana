# Changelog

## Unreleased (NEXT PHASE)

- Interactive comparison on the Chakravala page: historical method with composition shortcuts (stops at the first eligible signed norm U), ordinary two-sided cyclic method (T) and continued fractions (stage I), in exact BigInt arithmetic. Shows states, multipliers, admissibility and minimization evidence, composition branch, Pell checks and raw transition savings T − U.
- New engine `site/engine/chakravala-historical.js` and tests `tests/chakravala-historical.test.mjs`. JavaScript reconstruction of the Lean definitions; not formally verified. No Lean files changed.
- Nīlakaṇṭha's Mars, Jupiter and Saturn (Tantrasaṅgraha 2.60–67, 7.4b–6) on the Nīlakaṇṭha page: date or ahargaṇa input, historical (H1) or modern (M) sine layer, both step-3 readings, the four intermediate stages, mean and true longitude, latitude, the difference between the readings, and a modern reference (JPL approximate elements, not Horizons). New engines `site/engine/tantrasangraha-sine.js` and `site/engine/nilakantha-outer.js`, tests, `docs/nilakantha-outer.md` and the validation generator `tools/validate-nilakantha-outer.mjs`. The Mercury/Venus engine and its outputs are unchanged; the epoch-value signs, first fitted, are now recorded as confirmed against R-S Table 1.7. JavaScript reconstruction; not formally verified. No Lean files changed.

## v1.1.0 — Historical Chakravala

- Integrates fourteen verified Lean modules (167 additional theorems) without changing the earlier mathematical modules.
- Historical composition at the first eligible norm, universal fundamental-solution correctness, exact fuel threshold, explicit bound and total solver.
- Local tie diamond, absolute-norm invariance, common stopping times, and universal returned-pair agreement.
- Eleven kernel-checked interface regressions and a separate executable demo.
- Strict CI audit for 187 extension declarations alongside the original 17 baseline declarations; 195 distinct overall.
- Updated documentation and interactive-page explanation. The JavaScript engine still demonstrates the ordinary cyclic method.
- Clean-project reproduction on 9 December 2026: 38 mathematical modules and root rebuilt, 2,287 jobs, pinned dependency caches reused, no unapproved axioms. No new classical theorem or unqualified priority claim.

## v1.0.0

Original verified raw Chakravala solver and other mathematics/astronomy modules. DOI: https://doi.org/10.5281/zenodo.25005974.

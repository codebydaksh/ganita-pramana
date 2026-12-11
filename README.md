# Ganita Pramana

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25005973.svg)](https://doi.org/10.5281/zenodo.25005973)

Ancient Indian mathematics and astronomy: historical source studies, executable
reconstructions, mathematical formalizations in Lean 4, and numerical comparisons.

Author: [codebydaksh](https://github.com/codebydaksh)

Repository: https://github.com/codebydaksh/ganita-pramana

## Method and scope

Each module aims to document the source, implement the stated rule or an explicitly
labelled reconstruction, check mathematical claims or numerical accuracy, and provide
an interactive page. Source readings, modelling assumptions, exceptions and unresolved
historical questions are recorded in `sources/` and `docs/`. Not every historical claim
or numerical model has a formal proof. Some modules remain research previews.

## Modules

| # | Module | Status |
|---|---|---|
| 1 | Katapayadi decoder and encoder | Implemented; source review continues |
| 2 | Brahmagupta's arithmetic rules | Implemented; selected Lean theorems |
| 3 | Chakravala and Pell's equation | Lean termination, fundamentality, historical composition shortcuts, total solver and tie-independent stopping times |
| 4 | Narayana Pandita's magic squares and cow sequence | Implemented; selected Lean theorems including the exact count 384 |
| 5 | Madhava's pi series and corrections | Implemented; selected checks |
| 6 | Shyenachiti falcon altar | Planned |
| 7 | Astronomy core: mean motions and modern comparisons | Numerical reconstruction |
| 8 | Surya Siddhanta true positions | Numerical reconstruction |
| 9 | Aryabhatiya eclipse model | Numerical comparison with NASA catalogues |
| 10 | Nilakantha's Mercury and Venus model | Numerical reconstruction; fitted sign choices disclosed |

## Main formalization

For every non-square integer n > 1, the implemented two-sided cyclic rule (without
historical composition shortcuts) terminates and returns the fundamental Pell solution.
The library uses Mathlib's independent `Pell.IsFundamental` definition.

- `ChakravalaProgramAll.chakravala_halts_all`: halting and norm +1.
- `ChakravalaNontrivial.chakravala_solves`: nontriviality.
- `ChakravalaCF.chakravala_first_cf`: first positive Pell convergent.
- `PellMin.chakravala_least`: minimality.
- `PellFundamental.chakravala_fundamental` and `chak_more_fuel`: fundamentality and fuel stability.
- `ChakravalaRuns.run_fundamental` and `runs_agree`: every admissible raw best-choice run terminates at the same normalized fundamental solution, regardless of tie-breaking.
- `ChakravalaSteps.stage_count` and `run_count`: I = T + S and ceil(I/2) <= T <= I, with T < I if S > 0. Here T counts raw transitions from (1,0,1), S counts skips, and I is the first positive Pell stage (not necessarily the continued-fraction period length). This is not a runtime or bit-complexity bound.
- `Pandiagonal384.count_384`: exactly 384 pandiagonal 4x4 magic squares on 1..16.

The mathematical foundations are classical. See [prior work](docs/prior-work.md)
and the [priority record](docs/priority/chakravala.md) for the qualified novelty
assessment and search limitations.

## Historical Chakravala (v1.1.0)

The historical extension verifies the first positive-time state whose signed norm belongs to {±1, ±2, ±4}, all corresponding composition branches, and the fundamental solution for every admissible tie-breaking policy. The total executable `ChakravalaFuel.historicalSolve` uses internal fuel 2n³+1 and rejects invalid inputs. Absolute norms, first eligible times, first positive-unit times and returned pairs are tie-independent. See [the detailed specification and exact examples](docs/historical-chakravala.md).

The classical tie mechanism is already described by Bauval (2014). To our knowledge, this is the first publicly documented end-to-end machine-checked formalization of the two-sided Chakravala algorithm establishing termination and fundamental-solution correctness with historical composition shortcuts and arbitrary admissible multiplier tie-breaking. This is a qualified assessment based on the recorded searches, not proof of absence. The website demonstrates the ordinary cyclic method and, in a separate comparison, a JavaScript reconstruction of the historical method alongside continued fractions; the JavaScript is tested but not formally verified. Run `lake env lean Demo.lean` from `lean/` for the verified historical interface.

## Repository layout

```text
site/                 static website and shared JavaScript engines
tests/               Node test suites
lean/                pinned Lean 4 project and dependency manifest
   GanitaPramana/     canonical Lean modules
sources/             source records, bibliography and numerical data
docs/                methods and per-module notes
tools/               reproducibility utilities and strict axiom audit
.github/workflows/   CI
```

## Reproduce

From the repository root (Node 22 recommended, Lean installed through elan):

```bash
node --test tests/*.test.mjs
cd lean
lake exe cache get
lake build
cd ..
node tools/verify-axioms.mjs
node tools/verify-extension-axioms.mjs
```

For the website, run `python tools/serve-site.py` from the root
and open http://127.0.0.1:8001.

The pinned toolchain is Lean 4.35.0 with Mathlib v4.35.0. The v1.0.0 build (2,273 jobs), 17 principal audits and 80 JavaScript tests passed. The v1.1.0 clean-project rebuild (2,287 jobs) rebuilt all 38 mathematical modules and root with pinned dependency caches, and passed 187 extension plus 17 baseline audits (195 distinct declarations). Both audit scripts accept only `propext`,
`Classical.choice` and `Quot.sound` (or no axioms); these are standard Lean foundations.
The numerical comparisons and JavaScript tests supplement, not replace, the Lean proofs.

## Citation

If you use Ganita Pramana in your research, please cite:

codebydaksh. (2026). *Ganita Pramana: ancient Indian mathematics and astronomy, rebuilt and verified* (v1.1.0) [Computer software]. Zenodo. https://doi.org/10.5281/zenodo.25020382

Use the version-specific DOI displayed by Zenodo for the corresponding release. The concept DOI covers all versions.

- **Version-specific DOI (v1.1.0):** https://doi.org/10.5281/zenodo.25020382
- **Version-specific DOI (v1.0.0):** https://doi.org/10.5281/zenodo.25005974
- **Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25005973
- **Interactive website:** https://codebydaksh.github.io/ganita-pramana/

## Licence

Original software and Lean code: MIT (see [LICENSE](LICENSE)). Original explanatory
text, independently prepared translations and original data compilations: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Third-party material, historical editions and external datasets are not relicensed by
this project; see source-specific notices and [content licensing](docs/LICENSING.md).

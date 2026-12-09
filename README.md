# Ganita Pramana

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25005974.svg)](https://doi.org/10.5281/zenodo.25005974)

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
| 3 | Chakravala and Pell's equation | Lean termination, correctness, fundamentality, arbitrary best-choice runs and iteration bounds |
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
```

For the website, run `python tools/serve-site.py` from the root
and open http://127.0.0.1:8001.

The pinned toolchain is Lean 4.35.0 with Mathlib v4.35.0. The combined release build (2,273 jobs), all 17 principal axiom audits and all 80
JavaScript tests passed locally on 9 December 2026. The 17-declaration audit accepts only `propext`,
`Classical.choice` and `Quot.sound` (or no axioms); these are standard Lean foundations.
The numerical comparisons and JavaScript tests supplement, not replace, the Lean proofs.

## Citation

If you use Ganita Pramana in your research, please cite:

codebydaksh. (2026). *Ganita Pramana: ancient Indian mathematics and astronomy, rebuilt and verified* (v1.0.0) [Computer software]. Zenodo. https://doi.org/10.5281/zenodo.25005974

- **Version-specific DOI (v1.0.0):** https://doi.org/10.5281/zenodo.25005974
- **Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25005973
- **Interactive website:** https://codebydaksh.github.io/ganita-pramana/

## Licence

Original software and Lean code: MIT (see [LICENSE](LICENSE)). Original explanatory
text, independently prepared translations and original data compilations: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Third-party material, historical editions and external datasets are not relicensed by
this project; see source-specific notices and [content licensing](docs/LICENSING.md).

# Historical Chakravala: verified composition shortcuts (v1.1.0)

Author/Developer: codebydaksh. A formalization of classical mathematics, not a claim of a new classical theorem. To our knowledge, this is the first publicly documented end-to-end machine-checked formalization of the two-sided Chakravala algorithm establishing termination and fundamental-solution correctness with historical composition shortcuts and arbitrary admissible multiplier tie-breaking. This is a qualified assessment based on the recorded searches, not proof of absence.

## Specification

For every integer n > 1 that is not a square, an admissible run starts at (1,0,1), uses positive multipliers m minimizing |m² − n| subject to k dividing a + bm, and takes the signed raw step. All times are positive raw indices, including initialization. Let U be the first positive time at which k is in {1, −1, 2, −2, 4, −4}; let T be the first positive time at which k = 1. The historical reconstruction stops cycling at U and applies the corresponding composition formula.

Write A = |a|, B = |b| at U. In `shortcutValue`, k = 1 returns (A,B). For k = −1, ±2, or ±4 with A even, the formula is ((A²+nB²)/|k|, 2AB/|k|). For k = +4 with A odd, take the cube of (A+B√n)/2, yielding (A(A²−3)/2, B(A²−1)/2). For k = −4 with A odd, first obtain (c,d) = (A(A²+3)/2, B(A²+1)/2) by the cube, then return (c²+nd²,2cd). The formal implementation uses integer expressions, with the necessary exactness and first-eligible hypotheses proved. The first-eligible condition is essential; arbitrary later norm-four states need not give the fundamental solution.

| Result | Lean declaration (namespace below `GanitaPramana`) |
|---|---|
| Fundamental solution for every admissible run at U | `ChakravalaHistorical.historical_fundamental` |
| Existence of U and T, U ≤ T, strict saving iff k_U ≠ 1 | `ChakravalaHistorical.historical_run` |
| Finite prefix extends to an admissible run and the first eligible value is fundamental | `ChakravalaPrefix.prefix_extends`, `prefix_historical` |
| Exact fuel threshold (none below U, stable result at and above U) | `ChakravalaHistoricalAlg.historical_value` |
| U ≤ 2n³+1 for every admissible run | `ChakravalaFuel.adm_first_le_histFuel` |
| Total interface, fundamental result and invalid-input rejection | `ChakravalaFuel.solve_correct`, `solve_none_small`, `solve_none_square` |
| Local two-step tie diamond | `ChakravalaTieLocal.diamond_run` |
| Equal absolute k at every time and equal signed k at unit norm | `ChakravalaTieIndep.abs_k_eq`, `unit_k_eq` |
| Common first eligible and first positive-unit times | `ChakravalaTieIndep.common_times` |
| Same returned pair for every admissible run | `ChakravalaSolveSpec.solve_universal`, `value_indep` |

At an intermediate tie diamond, the states need not be equivalent; the invariant is equality of absolute norm and rejoining up to common coordinate sign with the same signed norm. The returned pair, U and T are independent of tie-breaking. These are not claims of equality of all signed states. Bauval (2014, footnote 6 and §5) is classical prior work on the tie mechanism and absolute-norm invariance.

## Examples

The following positive-index counts are kernel-checked for **every** admissible run (`ChakravalaTieIndep.univ_5`, `univ_13`, `univ_21`, `univ_61`).

| n | U | T | T−U | Fundamental (x,y) |
|---:|---:|---:|---:|---|
| 5 | 1 | 2 | 1 | (9,4) |
| 13 | 3 | 6 | 3 | (649,180) |
| 21 | 1 | 4 | 3 | (55,12) |
| 61 | 2 | 14 | 12 | (1766319049,226153980) |

Counts include initialization and exclude the composition operations. They are not a runtime or bit-complexity guarantee. The original raw continued-fraction accounting remains unchanged. Numerical example continued-fraction indices are not additional kernel-checked example declarations.

## Executable interface

From `lean/`, after building:

```sh
lake env lean Demo.lean
```

`GanitaPramana.ChakravalaFuel.historicalSolve : Int → Option (Int × Int)` returns `some (x,y)` for valid n, with Mathlib's `Pell.IsFundamental`, and `none` for n ≤ 1 or a perfect square. It uses internal fuel 2n³+1, not a caller-provided budget. `ChakravalaSolveTests` contains eleven kernel-checked interface regressions. `#eval` in `Demo.lean` is compiler evaluation, not itself a proof.

## Verification and scope

The release's 38 mathematical modules and root were rebuilt from an isolated clean project on 9 December 2026 with Lean 4.35.0, pinned Mathlib v4.35.0 and all nine exact dependency revisions. Existing dependency caches were copied; no compiled project artifacts were reused. The build completed 2,287 jobs. The 187 extension audits (182 theorems and five selected definitions) and 17 baseline audits give 195 distinct declarations, nine overlapping. All use only `propext`, `Classical.choice`, `Quot.sound`, or no axioms. Of the 182 extension theorems, 167 are in the fourteen newly integrated modules and fifteen are in Runs and Steps. The pinned source bytes are recorded in `historical-source-sha256.txt`. Historical development comments saying a file was not yet compiled are retained to preserve the verified bytes; the final integrated rebuild supersedes them.

The interactive page now also contains a browser comparison of the historical method, the ordinary two-sided cyclic method and continued fractions (`site/engine/chakravala-historical.js`, tests in `tests/chakravala-historical.test.mjs`). That JavaScript is a reconstruction of the Lean definitions above, tested against the Lean-verified examples and two independent methods; it is not itself formally verified. The verified historical solver remains the Lean interface. Continued-fraction stage counts shown there are numerical observations. No claim of a verified Sanskrit transcription, runtime optimality, or classical novelty is made. See [priority record](priority/chakravala.md) and [prior work](prior-work.md). AI assistants helped draft code, mathematical arguments, tests and exposition; the kernel checks the formal results and the author is responsible for the release.

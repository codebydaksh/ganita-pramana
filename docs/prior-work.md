# Prior work and what is (and is not) new here

Searches through 2026-12-09 covered published literature, formalization repositories and publicly indexed discussions.
Coverage was not exhaustive; live Zulip, comprehensive repository history, institutional projects and some archived source contents
were not fully checked. "Not found" means not found in these searches, not proof of absence.

## Chakravala and Pell's equation: machine-checked or machine-related work
| Work | Tool | What it proves | Rule for m |
|---|---|---|---|
| T. Aminev, "Chakravala Method Verified in Coq", Zenodo 10.5281/zenodo.21204923 (5 Jul 2026), github.com/ablearthy/fv | Coq/Rocq, mathcomp, Equations | returns a solution; non-trivial for non-square n; terminates (finite injective cycle). Not minimality. | one-sided: m' = isqrt n - ((isqrt n + m) mod k), the class member just below sqrt n |
| J. Leslie-Hurd, Haskell package `arithmetic` 1.6 (2020), module Arithmetic.Pell | Haskell (uses OpenTheory primitives) | implementation only; no proof of the Pell module found (source and the 2019 blog post "Small Squares" mention no proof) | two-sided, least \|m^2 - n\| (`minM`) |
| M. Geißer, M. Stoll, Mathlib `NumberTheory/Pell.lean` (2023) | Lean 4 | existence, fundamental solution, all solutions are powers; TODO there: link to continued fractions | no algorithm |
| M. Eberl, AFP "Pell's Equation" (2018); "Formalising Continued Fractions (with applications to Pell's equation)", CICM 2026, LNCS 16907, pp. 151–166 (2027 proceedings; online 2026), DOI 10.1007/978-3-032-38214-6_9 | Isabelle/HOL | AFP Continued Fractions (2024) establishes the convergent characterization of fundamental Pell solutions and an executable solver | no chakravala |
| M. Acewicz, K. Pak, "Pell's Equation", Formalized Mathematics 25(3) (2017), and FedCSIS 2017 | Mizar | existence, infinitude, all solutions powers of the least | no algorithm |

**Scope of the contribution:** A machine-checked proof that a program implementing the two-sided chakravala rule halts and returns the fundamental Pell solution. No unqualified first claim is made.
The underlying mathematics is classical. Eberl's continued-fraction and Pell formalizations are
substantial prior work on the mathematical foundations, and Aminev verifies a one-sided variant.
In addition to the deterministic program, `ChakravalaRuns` verifies fundamentality and normalized
answer agreement for arbitrary admissible runs, and `ChakravalaSteps` verifies exact transition
accounting and bounds. These are formalization contributions; no claim is made that the underlying
classical mathematics is new. Historical composition shortcuts were outside the v1.0.0 scope; v1.1.0 formalizes them. See [historical formalization](historical-chakravala.md) and [refreshed priority record](priority/chakravala.md).

## Paper proofs relevant to Track A (minimality)
- Selenius, Historia Mathematica 2 (1975) 167-184 (free PDF): chakravala as a half-regular best-approximation
  continued fraction; states that it gives the least solution (pp. 174-178; example sqrt 2081 on p. 178).
- Selenius, Acta Acad. Aboensis 22(2) (1960) and 23(10) (1963): full theory; no free PDF found.
- Ayyangar, J. Indian Math. Soc. 18 (1929-30) 225-248; Current Science 6 (1938) 602-604; Math. Student 8 (1940)
  159-166; J. Mysore Univ. A 1 (1940-41) 21-32, 97-117 (scans: UKy Ayyangar archive; numbertheory.org/PDFS/aak.pdf).
- Bauval, arXiv:1406.6809 (2014): halting, local tie structure and absolute-norm invariance; not minimality.
- Matthews, Robertson, White, Math. Comp. 79 (2010) 485-499 (free PDF): nearest-square CF; Lemma 1 and section 5:
  the first period end gives the least +-1 solution.
- Mitter, HAL hal-04173618 (2023): Proposition 5.12, the solution at the end of the first cycle is fundamental.
- Edwards, Fermat's Last Theorem (GTM 50, 1977), section 1.9, exercises p. 35.
- Srinivas, IMSc lecture notes "Optimality of cakravala".

## Other machine-checked or computational work touching our modules (must be cited)
- Brahmagupta's composition identity (bhavana): M. Drake Stapleton, Zenodo 24771344 (2026), Lean 4, https://doi.org/10.5281/zenodo.24771344. Also implicit
  in Mathlib's Z[sqrt d] norm. **Our Brahmagupta module is not the first Lean bhavana.**
- Brahmagupta's cyclic-quadrilateral formula in Lean 4: J. Bald, Zenodo 23653239 and 10.5281/zenodo.24296363 (2026).
- Madhava-Leibniz series: K. Pak, "Leibniz Series for pi", Formalized Mathematics (2016), Mizar.
- Narayana's cow sequence: J. Shallit, "The Narayana Morphism and Related Words", arXiv:2503.01026 (2025, Walnut);
  A. A. Mendels, TU Delft bachelor's thesis (2025, Walnut).
- Katapayadi and Aryabhata numeration decoding: Anusha, Nithya, Venketeswara Pai, Ramanathan, Current Science 112(3)
  (2017) 588-591 (software, not proofs).
- Narayana's panmagic square: A. Navas, "Khajuraho's magic square is an hypercube", arXiv:2608.06740 (2026), no
  machine check.
- Nearest-integer continued fractions in Drkkarana: Venketeswara Pai and Sriram, Ganita Bharati 41 (2019) 69-89.
- Surya Siddhanta mean motions, nodes, lunar latitude: A. Narayanan (and N. Oak), IJHS 58-60 (2023-2025),
  numerical comparisons.
- Madhava's corrections and Kerala arcsine: V. N. Krishnachandran, arXiv:2405.11134, 2405.11144, 2411.08296 (Maxima).

## Narayana's 384 pandiagonal 4x4 squares
- Narayana states 384; Rosser and Walker (1938) proved the count; Vijayaraghavan (1941) gave a simpler proof.
- No machine-checked proof found by any of the three searches. Ours: Pandiagonal384.lean, `count_384`.

## Still to do before the paper
- Continue primary-source comparison as needed; Mitter v1, Proposition 5.12, has been inspected.
- Refresh the literature and formalization priority search before claiming novelty publicly.

## Qualified historical-extension priority

To our knowledge, this is the first publicly documented end-to-end machine-checked formalization of the two-sided Chakravala algorithm establishing termination and fundamental-solution correctness with historical composition shortcuts and arbitrary admissible multiplier tie-breaking. This is a qualified assessment based on the recorded searches, not proof of absence. See the [search limitations and prior work](priority/chakravala.md).

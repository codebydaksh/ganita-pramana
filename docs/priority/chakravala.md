# Priority record: chakravala and Pell's equation

Scope: the two-sided multiplier rule, universal halting and correctness of the implemented
program, minimality, Mathlib fundamentality, arbitrary best-choice runs and exact transition counts.
This is a formalization of classical mathematics.

## Related formalizations and implementations

- Timur Aminev, *Chakravala Method Verified in Coq*, Zenodo, 5 July 2026,
  https://doi.org/10.5281/zenodo.21204923. The inspected development establishes termination
  and nontrivial correctness for a one-sided rule (the largest admissible multiplier below
  the square root). No minimality theorem was identified in that development.
- Michael Geißer and Michael Stoll, Mathlib's `NumberTheory/Pell.lean` (2023):
  existing theory of Pell solutions and the definition `Pell.IsFundamental`.
- Manuel Eberl, *Pell's Equation*, Isabelle Archive of Formal Proofs (2018);
  *Continued Fractions*, AFP (2024). The latter proves the relationship between Pell solutions,
  continued-fraction convergents and the fundamental solution and provides an executable solver.
  See also *Formalising Continued Fractions (With Applications to Pell's Equation)*,
  CICM 2026, LNCS 16907, pp. 151–166 (2027 proceedings, online 2026),
  https://doi.org/10.1007/978-3-032-38214-6_9.
  These results substantially overlap with the mathematical foundations of this work, not
  with the identified two-sided chakravala program.
- Mizar: M. Acewicz and K. Pak, *Pell's Equation*, Formalized Mathematics 25(3) (2017).
- J. Leslie-Hurd, Haskell package `arithmetic`, module `Arithmetic.Pell`: two-sided implementation;
  no machine-checked correctness proof was identified in the recorded searches.
- M. Drake Stapleton, *Universal Pell-Brahmagupta Diophantine Theory*,
  Zenodo, 3 December 2026, version 1.0.0, https://doi.org/10.5281/zenodo.24771344.
  Related Lean formalization of norm multiplicativity, Pell theory and certificates for
  D = 61 and 109. The available repository copy did not establish chakravala termination
  or minimality. Identity with the archived version was not independently confirmed.

## Classical mathematical and historical sources

- Ayyangar (1929–1941), Selenius (1975) and Bauval, arXiv:1406.6809 (2014).
- Matthews, Robertson and White, Math. Comp. 79 (2010), 485–499, on the nearest-square continued fraction.
- Pronob Mitter, *On the Brahmagupta-Fermat-Pell Equation: The Chakravāla or Cyclic algorithm revisited*,
  https://hal.science/hal-04173618v1 (submitted 29 July 2023), Proposition 5.12, pp. 50–51
  and subsequent discussion. This is relevant prior mathematical work on fundamentality.
- J. I. Liberati, arXiv:2308.02742 (2023), relevant work on chakravala and continued fractions.
- H. T. Colebrooke (translator), *Algebra, with Arithmetic and Mensuration* (1817),
  Vīja-gaṇita, §§83–87, printed pp. 175–178. The historical worked example for 61 uses
  composition shortcuts. The present program instead continues to k = +1.

## Verified baseline (9 December 2026)

`ChakravalaProgramAll.chakravala_halts_all` establishes halting with a Pell solution for every
non-square integer n > 1. `ChakravalaNontrivial.chakravala_solves` adds nontriviality.
`ChakravalaCF.chakravala_first_cf` identifies the terminal convergent.
`PellMin.chakravala_least` establishes minimality, and
`PellFundamental.chakravala_fundamental` establishes Mathlib fundamentality and fuel stability.

The local Lean 4.35.0 / Mathlib v4.35.0 build and the eight principal axiom audits passed.
The two-sided step correspondence accommodates tied best choices. `ChakravalaRuns.run_fundamental`
and `runs_agree` extend the result to every admissible raw best-choice run; `ChakravalaSteps.run_count`
establishes I = T + S, T <= I <= 2T, and T < I if S > 0. Both extension builds and nine axiom audits
passed locally on 9 December 2026. Historical shortcuts and runtime complexity are not covered.

## Scope of novelty

To our knowledge, the recorded searches have not identified an earlier machine-checked
proof that a program implementing this two-sided chakravala rule halts and returns the
fundamental Pell solution. This is a qualified priority assessment, not proof of absence.
The mathematical theory itself and the continued-fraction characterization of fundamental
Pell solutions are not new.

Searches through 9 December 2026 covered literature databases, formalization repositories
and publicly indexed discussions. Coverage was not exhaustive: live Zulip, comprehensive
repository history, institutional projects, dissertations and some archived source contents
were not fully accessible or systematically searched. See `docs/prior-work.md`.

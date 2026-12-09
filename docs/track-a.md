# Chakravala minimality: development record

Current status (9 December 2026): `chakravala_least` and `chakravala_fundamental` passed the local build and axiom audit. The later modules `ChakravalaRuns` and `ChakravalaSteps` extend the result to arbitrary admissible best-choice runs and exact transition counts; both compiled and passed their nine-declaration axiom audit. The earlier plans below are historical.

Goal (Lean): `chakravala n fuel (startState n)` returns the fundamental solution of x^2 - n y^2 = 1: every solution
(x, y) with y >= 1 has y >= b (the b returned). Equivalently, in Mathlib's terms (Mathlib.NumberTheory.Pell), the
returned pair is `Pell.IsFundamental`.

## Numerical facts (all non-square n <= 3000 unless stated)
1. Every state the program visits is a convergent p/q of the regular continued fraction of sqrt n.
2. The output equals the fundamental solution (2,946 values of n).
3. Convergents skipped by chakravala never have p^2 - n q^2 = +1 or -1.
4. b strictly increases along the run: 0 = b_0 < b_1 < b_2 < ... (40,471 steps).
5. Gap lemma (n <= 600, 25.5 million points): if b_t < y < b_(t+1), then |x^2 - n y^2| > min(|k_t|, |k_(t+1)|)
   for every x.
6. More precisely (n <= 400): inside a gap, the only lattice points with |x^2 - n y^2| < sqrt n are multiples
   u (a_t, b_t) (u >= 2, not coprime) and the single point (a_(t+1) - a_t, b_(t+1) - b_t), the skipped convergent.
7. That skipped point never has norm 0, +1 or -1 (40,471 steps).
A first attempt (the form k u^2 + 2 m u w + k' w^2 is > min(|k|,|k'|) for all u w < 0) is FALSE: the form is
indefinite; the gap condition must be used, not just signs.

## Proof outline (to be written in Lean)
- States: v_t = (a_t, b_t) with a_t, b_t >= 0, norms k_t. Consecutive states have determinant +-1 (from `cross`,
  ChakravalaCoprime), so they form a basis of Z^2; their bilinear value a_t a_(t+1) - n b_t b_(t+1) = +- m_t.
- A1 (monotone): b_(t+1) > b_t.
- A2 (gap): if b_t < y < b_(t+1) and |x^2 - n y^2| < sqrt n and gcd(x, y) = 1, then (x, y) = v_(t+1) - v_t.
  Route: write (x, y) = u v_t + w v_(t+1); y in the gap forces u w < 0 or w = 0; the size bound on
  |x - y sqrt n| (Legendre-type estimate) forces (u, w) = (-1, 1) or w = 0.
- A3: |N(v_(t+1) - v_t)| >= 2, from the best-choice inequalities (Bauval's Prop. 1).
- A4: at a state y = b_t, only x = a_t can give |x^2 - n y^2| = 1, and k_t = +1 first at the end.
- Conclusion: no solution with 1 <= y < b_T.
A2 is the hard part (real-number estimates with sqrt n). Alternative route: Mathlib's Legendre theorem
(`Real.exists_rat_eq_convergent`) gives that every Pell solution is a convergent; then one needs the
chakravala-to-convergent correspondence instead of A2. This was an alternative considered during development.

## Literature identified for the historical investigation
Selenius 1975 (Historia Math. 2, 167-184); Ayyangar 1929-41; nearest-integer / semi-regular continued fractions.

## Update 2026-12-08 evening: route chosen after the literature search
Paper proofs of minimality exist (Selenius 1975; Matthews-Robertson-White 2010, Lemma 1; Mitter 2023, Prop. 5.12).
No earlier machine-checked chakravala minimality proof was identified in the recorded searches. The shortest route (identified in the literature search, from Selenius/Ayyangar):
- Regular continued fraction of sqrt n: complete quotients alpha_j = (sqrt n + P_j)/Q_j, convergents p_j/q_j,
  p_j^2 - n q_j^2 = (-1)^(j+1) Q_(j+1).
- At a visited convergent j, the two candidate m are m0 = a_(j+1) Q - P (just below sqrt n) and m0 + Q.
  Choosing m0 moves to convergent j+1; choosing m0 + Q moves to j+2 and skips j+1. A skip forces a_(j+2) = 1.
- A skipped convergent cannot have norm +-1: then alpha_(j+2) = (sqrt n + m0)/1 >= sqrt n + 1 > 2, but a skip
  forces alpha_(j+2) < 2.
- So chakravala visits every +-1 convergent; the classical theorem (first convergent with norm +1 is fundamental)
  finishes.
Lean work, in order:
  T1. integer continued fraction of sqrt n (P_j, Q_j, a_j, p_j, q_j) and the norm identity (algebra, induction);
  T2. chakravala states = convergents, with skips only as above (uses parts 1-8);
  T3. classical minimality for convergents (every Pell solution is a convergent: Legendre's theorem, which Mathlib has
      as `Real.exists_rat_eq_convergent` for `GenContFract.of`; needs the link between T1 and Mathlib's `GenContFract`),
      or a direct lattice argument.

## T1 file (2026-12-08)
`lean/GanitaPramana/PellCF.lean`: integer continued fraction of sqrt n in division-free form
(Q_{j+1} = Q_{j-1} + a_j (P_j - P_{j+1})), the invariant P_j^2 + Q_{j-1} Q_j = n, the norm identity
p_j^2 - n q_j^2 = (-1)^(j+1) Q_{j+1}, the determinant identity, exact division Q_{j+1} = (n - P_{j+1}^2)/Q_j,
and the reduced-state bounds for j >= 1 (0 < Q_j, 0 < P_j <= r, r - P_j < Q_j <= r + P_j, a_j >= 1).
Checked in Python for every non-square n <= 5000, j < 200. Compiled and audited 2026-12-08 (3 build rounds).

## T2 file (2026-12-08, compiled and audited, round 4)
Sign check first (`tools/track_a_t2_check.py`, mirrors rawRun, choose and cf exactly): every non-square n <= 3000,
2,946 values, 40,471 steps, 17,777 skips, zero failures. Exact form found (Lean stage indexing, stage i holds
(p1, q1) = (p_{i-1}, q_{i-1}) and P_i, Q_i):
- raw state t = (e p1, e q1, (-1)^i Q_i) with e = +-1, and e_{t+1} = e_t (-1)^i (raw a, b can be negative);
- m_t = P_{i+1} -> stage i+1; m_t = P_{i+1} + Q_i -> stage i+2 (the plan's "m0 + Q" is P_{i+1} + Q_i);
- best choice of P_{i+1} + Q_i means 2 P_{i+1} + Q_i <= 2 Q_{i+1}; this alone forces a_{i+1} = 1 and Q_{i+1} >= 2.
So the skip argument needs no real numbers and no alpha_{j+2} < 2: it is integer arithmetic. Ties are not needed
either: the lemma holds for ANY best choice.
`lean/GanitaPramana/ChakravalaCF.lean`:
- `J_cf`: p1 = P q1 + Q q2, n q1 = P p1 + Q p2 (plus two companions), any partial quotients.
- `rep_step1`, `rep_step2`: the chakravala step from a stage, by exact division.
- `best_cases`: a best choice at stage i is P_{i+1} or P_{i+1} + Q_i (the latter with the inequality above).
- `next_rep`: next state is stage i+1, or stage i+2 with Q_{i+1} >= 2.
- `raw_visit`, `chak_first`, `chakravala_first_cf`: the program stops at (p_{i-1}, q_{i-1}) for the first stage
  i >= 1 with (-1)^i Q_i = +1.
The `linear_combination` identities were numerically checked during development; random evaluation is not a proof. The formal proof is checked by Lean.
Remaining for minimality (T3): the first convergent of norm +1 is the least positive solution.

## T3 file (2026-12-08, compiled and audited, round 5): TRACK A COMPLETE
Route: integer descent (Lagrange's argument), not Mathlib's `GenContFract`. `lean/GanitaPramana/PellMin.lean`.
Write (x, y) = alpha u_i + beta w_i in the basis of stage i; the norm is s_i (Q_i alpha^2 - 2 P_i alpha beta -
Q_{i-1} beta^2). With gamma = alpha - a_i beta: gamma < 0 gives form > 1 (concavity identity
a b G = (a b + g) Q' b^2 - g Q0 b^2 - a b Q g (a b + g)); gamma > beta gives form < -1 (from Q_{i+1} < 2 P_{i+1} + Q_i);
gamma = beta forces beta = 1, a_{i+1} = 1, vector u_{i+2}; otherwise descend. So every positive solution of
x^2 - n y^2 = +-1 is a stage vector (`descent`). With T2 and q_{i-1} non-decreasing: `chakravala_least`.
Numerics: all 345 solutions with n < 400, x < 3000 follow exactly these cases.

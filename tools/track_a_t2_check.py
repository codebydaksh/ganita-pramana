"""Track A, T2: numerical check that chakravala's raw states are continued-fraction stages.
Author: codebydaksh

Mirrors the Lean definitions exactly: rawRun / choose / step / a0 (ChakravalaProgram.lean, Chakravala.lean) and
cf (PellCF.lean). For every non-square n <= N it checks, at every step t until k = +1:
  * rawRun t = (e p1, e q1, (-1)^i Q_i) for the current stage i, with e = +-1;
  * m_t = P_{i+1} (next stage i+1) or m_t = P_{i+1} + Q_i (next stage i+2);
  * after a skip: 2 P_{i+1} + Q_i <= 2 Q_{i+1}, a_{i+1} = 1 and Q_{i+1} >= 2;
  * the identities p1 = P q1 + Q q2 and n q1 = P p1 + Q p2 at every stage;
  * the program stops at the first stage i >= 1 with (-1)^i Q_i = +1.
Usage: python tools/track_a_t2_check.py 3000
"""
import math, sys

def choose(n, s):
    a, b, k = s; K = abs(k); r = math.isqrt(n)
    ok = [m for m in (r - 2*K - 2 + i for i in range(4*K + 6)) if 0 < m and (a + b*m) % K == 0]
    best = ok[0] if ok else 1
    for m in ok:
        if abs(m*m - n) < abs(best*best - n): best = m
    return best

def step(n, m, s):
    a, b, k = s
    assert (a*m + n*b) % k == 0 and (a + b*m) % k == 0 and (m*m - n) % k == 0
    return ((a*m + n*b)//k, (a + b*m)//k, (m*m - n)//k)

def a0(n):
    r = math.isqrt(n); return r if n - r*r <= (r+1)**2 - n else r + 1

def cf(n, J):
    r = math.isqrt(n); x = (0, n, 1, 1, 0, 0, 1, 1); out = [x]
    for _ in range(J):
        P, Q0, Q, p1, q1, p2, q2, s = x; a = (r + P)//Q; Pn = a*Q - P
        x = (Pn, Q, Q0 + a*(P - Pn), a*p1 + p2, a*q1 + q2, p1, q1, -s); out.append(x)
    return out

def main(N):
    steps = skips = nvals = 0; bad = []
    for n in range(2, N + 1):
        r = math.isqrt(n)
        if r*r == n: continue
        C = cf(n, 2000)
        for i, (P, Q0, Q, p1, q1, p2, q2, s) in enumerate(C):
            if p1 != P*q1 + Q*q2 or n*q1 != P*p1 + Q*p2: bad.append((n, i, 'identity'))
        s = (1, 0, 1); i = 0; e = 1; t = 0
        while True:
            P, Q0, Q, p1, q1, p2, q2, _ = C[i]
            if s != (e*p1, e*q1, (-1)**i * Q): bad.append((n, t, 'stage')); break
            if t > 0 and s[2] == 1: break
            m = a0(n) if t == 0 else choose(n, s)
            Pn, Qn = C[i+1][0], C[i+1][2]
            if m == Pn: d = 1
            elif m == Pn + Q:
                d = 2; skips += 1
                if not (2*Pn + Q <= 2*Qn and (r + Pn)//Qn == 1 and Qn >= 2): bad.append((n, t, 'skip'))
            else: bad.append((n, t, 'm')); break
            e *= (-1)**i; s = step(n, m, s); i += d; t += 1; steps += 1
        first = next(j for j in range(1, len(C)) if (-1)**j * C[j][2] == 1)
        if i != first: bad.append((n, 'not first'))
        nvals += 1
    print(f'n <= {N}: {nvals} values, {steps} steps, {skips} skips, failures: {len(bad)}', bad[:5])

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3000)

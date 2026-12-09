# Empirical check (not a proof): Bhaskara's two-sided chakravala vs the fundamental Pell solution.
import math
def fundamental(n):
    # regular continued fraction of sqrt(n): first convergent with p^2 - n q^2 = 1
    a0 = math.isqrt(n); m, d, a = 0, 1, a0
    p0, p1, q0, q1 = 1, a0, 0, 1
    while p1*p1 - n*q1*q1 != 1:
        m = d*a - m; d = (n - m*m)//d; a = (a0 + m)//d
        p0, p1 = p1, a*p1 + p0; q0, q1 = q1, a*q1 + q0
    return p1, q1
def chakravala2(n, tie='smaller'):
    # state a^2 - n b^2 = k (signed). start a = m nearest sqrt(n), b = 1.
    s = math.isqrt(n)
    a = s if (n - s*s) <= ((s+1)**2 - n) else s+1
    b, k = 1, a*a - n
    steps = 0
    while k != 1:
        K = abs(k)
        # m > 0 with (a + b m) % K == 0, minimizing |m^2 - n|
        r = (-a * pow(b, -1, K)) % K if K > 1 else 0
        cands = []
        lo = max(1, s - 2*K - 2)
        mm = lo + ((r - lo) % K) if K > 1 else lo
        while mm <= s + 2*K + 2:
            cands.append(mm); mm += K if K > 1 else 1
        best = min(abs(c*c - n) for c in cands)
        tied = [c for c in cands if abs(c*c - n) == best]
        m = min(tied) if tie == 'smaller' else max(tied)
        a, b, k = (a*m + n*b)//K, (a + b*m)//K, (m*m - n)//k
        a, b = abs(a), abs(b)
        steps += 1
        assert a*a - n*b*b == k, (n, a, b, k)
        if steps > 10**6: raise RuntimeError(n)
    return a, b
bad = {}
N = 20000
for n in range(2, N):
    if math.isqrt(n)**2 == n: continue
    f = fundamental(n)
    for tie in ('smaller', 'larger'):
        if chakravala2(n, tie) != f: bad.setdefault(tie, []).append(n)
print('checked nonsquare n <', N)
print('mismatches with fundamental solution:', {t: (len(v), v[:10]) for t, v in bad.items()})

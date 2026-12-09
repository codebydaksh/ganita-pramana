// Module 3: the chakravala method (Bhaskara II, Bijaganita, 1150), with BigInt.
// Bhaskara's rule: from a^2 - n b^2 = k, choose m > 0 with (a + b m) divisible by |k| and |m^2 - n| as small
// as possible; then a' = (a m + n b)/|k|, b' = (a + b m)/|k|, k' = (m^2 - n)/k. Stop when k = 1.
const abs = (x) => (x < 0n ? -x : x);
export function isqrt(n) { if (n < 2n) return n; let x = BigInt(Math.floor(Math.sqrt(Number(n)))); while (x * x > n) x--; while ((x + 1n) * (x + 1n) <= n) x++; return x; }
const mod = (a, m) => ((a % m) + m) % m;

export function chakravala(nIn, { tie = 'smaller', maxSteps = 100000 } = {}) {
  const n = BigInt(nIn), s = isqrt(n);
  if (s * s === n) throw new Error('n is a square');
  let a = n - s * s <= (s + 1n) * (s + 1n) - n ? s : s + 1n, b = 1n, k = a * a - n;
  const steps = [{ a, b, k, m: null }];
  while (k !== 1n) {
    const K = abs(k);
    // candidates m = m0 + t K in a window around sqrt(n); the best always lies within 2K of sqrt(n)
    let best = null;
    for (let m = s - 2n * K - 2n; m <= s + 2n * K + 2n; m++) {
      if (m <= 0n || mod(a + b * m, K) !== 0n) continue;
      const d = abs(m * m - n);
      if (best === null || d < best.d || (d === best.d && tie === 'larger')) best = { m, d };
    }
    const m = best.m;
    const a2 = abs((a * m + n * b) / K), b2 = abs((a + b * m) / K), k2 = (m * m - n) / k;
    if (a2 * a2 - n * b2 * b2 !== k2) throw new Error('invariant broken');
    a = a2; b = b2; k = k2;
    steps.push({ a, b, k, m });
    if (steps.length > maxSteps) throw new Error('no termination within maxSteps');
  }
  return { a, b, steps };
}

// The fundamental (least) solution from the regular continued fraction of sqrt(n), for checking.
export function fundamental(nIn) {
  const n = BigInt(nIn), a0 = isqrt(n);
  let m = 0n, d = 1n, a = a0, p0 = 1n, p1 = a0, q0 = 0n, q1 = 1n;
  while (p1 * p1 - n * q1 * q1 !== 1n) {
    m = d * a - m; d = (n - m * m) / d; a = (a0 + m) / d;
    [p0, p1] = [p1, a * p1 + p0]; [q0, q1] = [q1, a * q1 + q0];
  }
  return { a: p1, b: q1 };
}

// Madhava's series for pi with end corrections, in exact rational arithmetic (BigInt).
// pi/4 ~ S(n) + (-1)^n F(n), S(n) = 1 - 1/3 + ... + (-1)^(n-1)/(2n-1).

export const PI_DIGITS = '3.14159265358979323846264338327950288419716939937510582097494459230781640628620899';

const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const norm = ([p, q]) => { if (q < 0n) { p = -p; q = -q; } const g = gcd(p, q) || 1n; return [p / g, q / g]; };
const add = (a, b) => norm([a[0] * b[1] + b[0] * a[1], a[1] * b[1]]);
const mul = (a, b) => norm([a[0] * b[0], a[1] * b[1]]);

export const CORRECTIONS = {
  none: () => [0n, 1n],
  F1: (n) => [1n, 4n * n],
  F2: (n) => [n, 4n * n * n + 1n],
  F3: (n) => [n * n + 1n, n * (4n * n * n + 5n)],
};

export function leibniz(n) {
  let s = [0n, 1n];
  for (let k = 1n; k <= BigInt(n); k++) s = add(s, [k % 2n ? 1n : -1n, 2n * k - 1n]);
  return s;
}

// Estimate of pi (exact rational) after n terms with correction F.
export function piEstimate(n, which = 'F3') {
  const N = BigInt(n);
  const s = leibniz(n);
  const f = CORRECTIONS[which](N);
  const sign = N % 2n ? -1n : 1n;
  return mul([4n, 1n], add(s, [sign * f[0], f[1]]));
}

export function toDecimal([p, q], digits = 40) {
  const neg = p < 0n; if (neg) p = -p;
  const ip = p / q; let r = p % q; let out = `${neg ? '-' : ''}${ip}.`;
  for (let i = 0; i < digits; i++) { r *= 10n; out += (r / q).toString(); r %= q; }
  return out;
}

// Number of correct decimal places, judged by |estimate - pi| < 0.5 * 10^-d (not by matching characters).
export function correctDecimals(frac, max = 70) {
  const [p, q] = frac;
  const S = 10n ** BigInt(max + 2);
  const piScaled = BigInt(PI_DIGITS.replace('.', '').slice(0, max + 3));
  const est = (p * S) / q; // floor
  let err = est - piScaled; if (err < 0n) err = -err;
  let d = 0;
  while (d < max && err * 2n < 10n ** BigInt(max + 2 - d - 1) * 1n) d++;
  return d;
}

// Smallest n whose estimate is accurate to the given number of decimals (search up to limit).
export function termsNeeded(which, decimals, limit = 4000) {
  for (let n = 1; n <= limit; n++) if (correctDecimals(piEstimate(n, which)) >= decimals) return n;
  return null;
}

// Brahmagupta's rules (Brahmasphutasiddhanta 18.30-35), as a step-by-step engine.
// Values: { s: 'dhana' | 'rna' | 'kha', m: magnitude >= 0 } for numbers,
//         { taccheda: true, num } for "a quantity whose divisor is zero" (18.35).
// Each operation returns { result, verse, rule } so the page can show which half-verse applied.

export const fromInt = (n) => (n > 0 ? { s: 'dhana', m: n } : n < 0 ? { s: 'rna', m: -n } : { s: 'kha', m: 0 });
export const toInt = (q) => (q.s === 'dhana' ? q.m : q.s === 'rna' ? -q.m : 0);
const KHA = { s: 'kha', m: 0 };

function diff(p, n) {
  if (p === n) return KHA;
  return n < p ? { s: 'dhana', m: p - n } : { s: 'rna', m: n - p };
}

export function add(x, y) {
  if (x.s === 'kha' && y.s === 'kha') return { result: KHA, verse: '18.30', rule: 'zero plus zero is zero' };
  if (y.s === 'kha') return { result: x, verse: '18.30', rule: `${name(x)} plus zero is ${name(x)}` };
  if (x.s === 'kha') return { result: y, verse: '18.30', rule: `zero plus ${name(y)} is ${name(y)}` };
  if (x.s === y.s) return { result: { s: x.s, m: x.m + y.m }, verse: '18.30', rule: `the sum of two ${plural(x)} is ${name(x)}` };
  const r = x.s === 'dhana' ? diff(x.m, y.m) : diff(y.m, x.m);
  return { result: r, verse: '18.30', rule: r.s === 'kha' ? 'a positive and a negative that are equal sum to zero' : 'a positive and a negative sum to their difference (sign of the larger)' };
}

export function sub(x, y) {
  if (y.s === 'kha') return { result: x, verse: '18.32', rule: x.s === 'kha' ? 'zero minus zero is zero' : `${name(x)} minus zero is ${name(x)}` };
  if (x.s === 'kha') return { result: { s: y.s === 'dhana' ? 'rna' : 'dhana', m: y.m }, verse: '18.32', rule: `zero minus a ${name(y)} is ${y.s === 'dhana' ? 'negative' : 'positive'}` };
  if (x.s !== y.s) return { result: { s: x.s, m: x.m + y.m }, verse: '18.32', rule: 'a positive taken from a negative, or a negative from a positive, is added' };
  const r = x.s === 'dhana' ? diff(x.m, y.m) : diff(y.m, x.m);
  return { result: r, verse: '18.31', rule: 'like quantities: the difference, sign reversed when the larger is taken away' };
}

export function mul(x, y) {
  if (x.s === 'kha' || y.s === 'kha') return { result: KHA, verse: '18.33', rule: 'a product with zero is zero' };
  const s = x.s === y.s ? 'dhana' : 'rna';
  return { result: { s, m: x.m * y.m }, verse: '18.33', rule: x.s === y.s ? `the product of two ${plural(x)} is positive` : 'the product of a positive and a negative is negative' };
}

export function div(x, y) {
  if (x.s === 'kha' && y.s === 'kha') return { result: KHA, verse: '18.34', rule: 'zero divided by zero is zero (khabhaktaṃ kham)' };
  if (y.s === 'kha') return { result: { taccheda: true, num: x }, verse: '18.35', rule: `${name(x)} divided by zero is left with zero as its divisor (taccheda)` };
  if (x.s === 'kha') return { result: { fraction: true, num: KHA, den: y, value: 0 }, verse: '18.35', rule: `zero divided by a ${name(y)} is left as a fraction with that divisor` };
  const s = x.s === y.s ? 'dhana' : 'rna';
  const g = gcd(x.m, y.m);
  return { result: { fraction: true, s, p: x.m / g, q: y.m / g }, verse: '18.34', rule: x.s === y.s ? `${name(x)} divided by ${name(y)} is positive` : `${name(x)} divided by ${name(y)} is negative` };
}

const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const name = (q) => ({ dhana: 'positive', rna: 'negative', kha: 'zero' })[q.s];
const plural = (q) => ({ dhana: 'positives', rna: 'negatives', kha: 'zeros' })[q.s];

export function show(r) {
  if (r.taccheda) return `${toInt(r.num)}/0`;
  if (r.fraction && r.p !== undefined) { const v = `${r.p}${r.q === 1 ? '' : '/' + r.q}`; return r.s === 'rna' ? `−${v}` : v; }
  if (r.fraction) return `0/${toInt(r.den)}`;
  const n = toInt(r);
  return n < 0 ? `−${-n}` : String(n);
}

// What a modern proof assistant's convention gives (Lean 4: x / 0 = 0 for Int and Rat).
export function leanConvention(op, a, b) {
  if (op === 'div') {
    if (b === 0) return '0';
    const g = gcd(Math.abs(a), Math.abs(b)); const p = a / g, q = b / g; const sg = (p < 0) !== (q < 0) && p !== 0 ? '−' : '';
    const P = Math.abs(p), Q = Math.abs(q); return p === 0 ? '0' : `${sg}${P}${Q === 1 ? '' : '/' + Q}`;
  }
  const v = op === 'add' ? a + b : op === 'sub' ? a - b : a * b;
  return v < 0 ? `−${-v}` : String(v);
}

export const OPS = { add, sub, mul, div };

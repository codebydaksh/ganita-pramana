// Katapayadi engine. Dependency-free ES module, shared by the website and the tests.
// Rules follow the Sadratnamala definition (see sources/katapayadi/sources.yaml):
//   na, ña and independent vowels are 0; consonant groups from ka, ṭa, pa, ya give 1-9;
//   in a conjunct the consonant just before the vowel counts; vowelless consonants are ignored;
//   digits are read right to left (first syllable = units digit).
// Variant "aryabhata_ii" (Mahasiddhanta 1.2): vowels carry no value, every consonant of a
// conjunct counts, read left to right.

// name (IAST, without inherent a), Devanagari letter, digit (null = unassigned)
export const CONSONANTS = [
  ['k', 'क', 1], ['kh', 'ख', 2], ['g', 'ग', 3], ['gh', 'घ', 4], ['ṅ', 'ङ', 5],
  ['c', 'च', 6], ['ch', 'छ', 7], ['j', 'ज', 8], ['jh', 'झ', 9], ['ñ', 'ञ', 0],
  ['ṭ', 'ट', 1], ['ṭh', 'ठ', 2], ['ḍ', 'ड', 3], ['ḍh', 'ढ', 4], ['ṇ', 'ण', 5],
  ['t', 'त', 6], ['th', 'थ', 7], ['d', 'द', 8], ['dh', 'ध', 9], ['n', 'न', 0],
  ['p', 'प', 1], ['ph', 'फ', 2], ['b', 'ब', 3], ['bh', 'भ', 4], ['m', 'म', 5],
  ['y', 'य', 1], ['r', 'र', 2], ['l', 'ल', 3], ['v', 'व', 4], ['ś', 'श', 5],
  ['ṣ', 'ष', 6], ['s', 'स', 7], ['h', 'ह', 8],
  ['ḷ', 'ळ', null], // value not yet confirmed from a primary source; reported, never guessed
];

const BY_NAME = new Map(CONSONANTS.map(([n, d, v]) => [n, { name: n, deva: d, value: v }]));
const BY_DEVA = new Map(CONSONANTS.map(([n, d, v]) => [d, { name: n, deva: d, value: v }]));

const VIRAMA = '्';
const NUKTA = '़';
const ZW = new Set(['‌', '‍']);
const IGNORED_MARKS = new Set(['ँ', 'ं', 'ः', 'ऽ', ':', 'ḥ', 'ṃ', 'ṁ', '̐']);
const isDevaMatra = (ch) => (ch >= 'ा' && ch <= 'ौ') || ch === 'ॢ' || ch === 'ॣ' || ch === 'ॕ' || ch === 'ॖ' || ch === 'ॗ';
const isDevaIndepVowel = (ch) => (ch >= 'ऄ' && ch <= 'औ') || ch === 'ॠ' || ch === 'ॡ';

// Aksara: { kind: 'vowel' | 'cv' | 'bare', text, cluster: [consonant...] }

export function segmentDevanagari(input) {
  const s = input.normalize('NFC');
  const out = [];
  let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (isDevaIndepVowel(ch)) {
      out.push({ kind: 'vowel', text: ch, cluster: [] });
      i++;
      continue;
    }
    if (BY_DEVA.has(ch)) {
      const start = i;
      const cluster = [BY_DEVA.get(ch)];
      i++;
      for (;;) {
        while (i < s.length && (s[i] === NUKTA || ZW.has(s[i]))) i++;
        if (s[i] === VIRAMA) {
          let j = i + 1;
          while (j < s.length && ZW.has(s[j])) j++;
          if (j < s.length && BY_DEVA.has(s[j])) {
            cluster.push(BY_DEVA.get(s[j]));
            i = j + 1;
            continue;
          }
          out.push({ kind: 'bare', text: s.slice(start, j), cluster });
          i = j;
          break;
        }
        if (i < s.length && isDevaMatra(s[i])) i++; // explicit vowel sign
        // otherwise inherent vowel a
        out.push({ kind: 'cv', text: s.slice(start, i), cluster });
        break;
      }
      continue;
    }
    i++; // anusvara, visarga, avagraha, punctuation, spaces, digits: no value
  }
  return out;
}

const IAST_CONS = [...BY_NAME.keys()].sort((a, b) => b.length - a.length);
const IAST_VOWELS = ['ai', 'au', 'ā', 'a', 'ī', 'i', 'ū', 'u', 'ṝ', 'ṛ', 'ḹ', 'e', 'o'];

function tokenizeIast(input) {
  const s = input.normalize('NFC').toLowerCase();
  const toks = [];
  let i = 0;
  while (i < s.length) {
    if (IGNORED_MARKS.has(s[i])) { i++; continue; }
    const v = IAST_VOWELS.find((x) => s.startsWith(x, i));
    if (v) { toks.push({ t: 'v', x: v }); i += v.length; continue; }
    const c = IAST_CONS.find((x) => s.startsWith(x, i));
    if (c) { toks.push({ t: 'c', x: c }); i += c.length; continue; }
    toks.push({ t: 'sep', x: s[i] });
    i++;
  }
  // ḷ is both a consonant (Dravidian ḷa) and the vocalic l. It is a consonant only before a vowel.
  for (let k = 0; k < toks.length; k++) {
    if (toks[k].t === 'c' && toks[k].x === 'ḷ' && !(toks[k + 1] && toks[k + 1].t === 'v')) toks[k] = { t: 'v', x: 'ḷ' };
  }
  return toks;
}

export function segmentIast(input) {
  const out = [];
  let cluster = [];
  let text = '';
  for (const tk of tokenizeIast(input)) {
    if (tk.t === 'c') { cluster.push(BY_NAME.get(tk.x)); text += tk.x; continue; }
    if (tk.t === 'v') {
      if (cluster.length) out.push({ kind: 'cv', text: text + tk.x, cluster });
      else out.push({ kind: 'vowel', text: tk.x, cluster: [] });
      cluster = []; text = '';
      continue;
    }
    if (cluster.length) out.push({ kind: 'bare', text, cluster });
    cluster = []; text = '';
  }
  if (cluster.length) out.push({ kind: 'bare', text, cluster });
  return out;
}

export function detectScript(input) {
  return /[ऀ-ॿ]/.test(input) ? 'devanagari' : 'iast';
}

export function segment(input) {
  return detectScript(input) === 'devanagari' ? segmentDevanagari(input) : segmentIast(input);
}

// Returns { number: string|null, digits: [...], trace: [...], warnings: [...] }
export function decode(input, { variant = 'standard' } = {}) {
  const aksaras = segment(input);
  const trace = [];
  const warnings = [];
  const digits = [];
  for (const a of aksaras) {
    if (variant === 'aryabhata_ii') {
      if (a.kind === 'vowel') { trace.push({ ...a, digit: null, note: 'vowel: no value in this variant' }); continue; }
      const ds = a.cluster.map((c) => c.value);
      trace.push({ ...a, digit: ds.join(''), counted: a.cluster.map((c) => c.name), note: 'every consonant counts' });
      for (const c of a.cluster) {
        if (c.value === null) warnings.push(`${c.name}a has no confirmed value`);
        digits.push(c.value);
      }
      continue;
    }
    if (a.kind === 'vowel') { trace.push({ ...a, digit: 0, note: 'independent vowel = 0' }); digits.push(0); continue; }
    if (a.kind === 'bare') { trace.push({ ...a, digit: null, note: 'consonant without vowel: not counted' }); continue; }
    const last = a.cluster[a.cluster.length - 1];
    let note = a.cluster.length > 1 ? `conjunct: only ${last.name} counts` : '';
    if (a.cluster.length === 2 && a.cluster[0].name === 'k' && a.cluster[1].name === 'ṣ') note += ' (kṣa read as k+ṣ; not discussed by Sarma 2012)';
    if (last.value === null) warnings.push(`${last.name}a has no confirmed value in our sources`);
    trace.push({ ...a, digit: last.value, counted: [last.name], note });
    digits.push(last.value);
  }
  const ok = digits.length > 0 && digits.every((d) => d !== null);
  const ordered = variant === 'aryabhata_ii' ? digits : [...digits].reverse();
  const number = ok ? ordered.join('').replace(/^0+(?=\d)/, '') : null;
  return { number, digits, trace, warnings, variant };
}

// Melakarta: first two syllables of the raga name, decoded right to left.
export function melakarta(name) {
  const aks = segment(name).filter((a) => a.kind !== 'bare');
  const first = aks.slice(0, 2);
  const ds = first.map((a) => (a.kind === 'vowel' ? 0 : a.cluster[a.cluster.length - 1].value));
  if (ds.length < 2 || ds.some((d) => d === null)) return null;
  return Number(`${ds[1]}${ds[0]}`);
}

// Encoding: digit -> possible consonants (classical sets only, ḷa excluded).
export const DIGIT_SYLLABLES = Array.from({ length: 10 }, (_, d) =>
  CONSONANTS.filter(([, , v]) => v === d).map(([n, deva]) => ({ iast: `${n}a`, deva })));

// For each digit of n, from units upward (the order syllables are written), the options.
export function encodeOptions(numStr) {
  const s = String(numStr).replace(/\D/g, '');
  if (!s) return [];
  return [...s].reverse().map((ch) => ({ digit: Number(ch), options: DIGIT_SYLLABLES[Number(ch)] }));
}

export function countEncodings(numStr) {
  return encodeOptions(numStr).reduce((acc, p) => acc * BigInt(p.options.length), 1n);
}

// Deterministic pick (index per position) so the UI can cycle through encodings.
export function encodeWith(numStr, picks = []) {
  const opts = encodeOptions(numStr);
  const chosen = opts.map((p, k) => p.options[(picks[k] ?? 0) % p.options.length]);
  return { iast: chosen.map((c) => c.iast).join(''), deva: chosen.map((c) => c.deva).join(''), parts: chosen };
}

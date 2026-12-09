// Bhutasankhya: numbers written as words for things (Moon = 1, eyes = 2, fires = 3, ...).
// Digits are read from the units place upwards: the first word is the units digit.
// A few words stand for two-digit numbers (teeth = 32, gods = 33, Manus = 14, ...); they fill two places.
// 'naga' (mountain) = 7 and 'naaga' (serpent, with long a) = 8 are different words.
// The word list below covers the words used in Surya Siddhanta 1.29-47, 2.17-22 and 2.34-37; segmentation of
// each compound into words is ours and is shown next to every verse in sources/astronomy/ss_verses.yaml.

export const WORDS = {
  // 0
  kha: 0, shunya: 0, vyoma: 0, viyat: 0, ambara: 0, abhra: 0,
  // 1
  rupa: 1, indu: 1, candra: 1, nishakara: 1, bhu: 1, eka: 1, shashi: 1,
  // 2
  yama: 2, yamala: 2, akshi: 2, locana: 2, dasra: 2, ashvi: 2, dvi: 2, netra: 2, kara: 2,
  // 3
  tri: 3, agni: 3, vahni: 3, guna: 3, shikhi: 3, rama: 3, jvalana: 3, pavaka: 3,
  // 4
  veda: 4, arnava: 4, sagara: 4, abdhi: 4, krta: 4, catur: 4,
  // 5
  ishu: 5, shara: 5, aksha: 5, margana: 5, artha: 5, panca: 5, bana: 5, vishaya: 5,
  // 6
  rasa: 6, rtu: 6, shat: 6, anga: 6,
  // 7
  sapta: 7, adri: 7, naga: 7, aga: 7, parvata: 7, bhudhara: 7, bhumidhara: 7, muni: 7, svara: 7, turaga: 7,
  // 8
  vasu: 8, ashta: 8, ashtaka: 8, gaja: 8, sarpa: 8, bhujanga: 8, kunjara: 8, naaga: 8, ahi: 8,
  // 9
  anka: 9, nanda: 9, go: 9, randhra: 9, nava: 9, chidra: 9,
  // two places
  rudra: 11, isha: 11, surya: 12, arka: 12, bhaskara: 12, ravi: 12, vishve: 13, manu: 14, indra: 14, tithi: 15, atyashti: 17, atidhrti: 19, nakha: 20, tattva: 25, akrti: 22, jina: 24, rada: 32, sura: 33, deva: 33,
};

// 'khacatushka' (four zeros) and similar: a word repeated n times.
export const REPEAT = { khacatushka: ['kha', 4] };

// words: array in the order they appear in the verse (units first). Returns a BigInt-safe Number.
export function decode(words) {
  let digits = ''; // most significant first, built by prepending
  for (const w0 of words) {
    if (REPEAT[w0]) { const [w, k] = REPEAT[w0]; for (let i = 0; i < k; i++) digits = String(WORDS[w]) + digits; continue; }
    if (!(w0 in WORDS)) throw new Error(`unknown word: ${w0}`);
    digits = String(WORDS[w0]) + digits;
  }
  return Number(digits);
}

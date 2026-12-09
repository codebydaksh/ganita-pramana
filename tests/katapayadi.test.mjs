// Every expected value here is taken from sources/katapayadi/sources.yaml (with its citation).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { decode, melakarta, encodeWith, encodeOptions, countEncodings } from '../site/engine/katapayadi.js';

const sourced = [
  // Sadratnamala 4.2: circumference of a circle of diameter 10^17
  ['pi, Devanagari', 'भद्राम्बुधिसिद्धजन्मगणितश्रद्धा स्म यद् भूपगीः', '314159265358979324'],
  ['pi, IAST', 'bhadrāmbudhisiddhajanmagaṇitaśraddhā sma yad bhūpagīḥ', '314159265358979324'],
  ['pi, IAST without spaces', 'bhadrāmbudhisiddhajanmagaṇitaśraddhāsmayadbhūpagīḥ', '314159265358979324'],
  // Narayaniyam closing phrase, Kali day count (Sarma 2012, p. 40 n. 8)
  ['Narayaniyam, Devanagari', 'आयुरारोग्यसौख्यम्', '1712210'],
  ['Narayaniyam, IAST', 'āyurārogyasaukhyam', '1712210'],
  // Sarma 2012, p. 40 and p. 47
  ['naṭanara', 'naṭanara', '2010'],
  ['rāghavāya', 'राघवाय', '1442'],
];

for (const [label, text, expected] of sourced) {
  test(`decodes ${label}`, () => {
    const r = decode(text);
    assert.equal(r.number, expected);
    assert.deepEqual(r.warnings, []);
  });
}

test('Aryabhata II variant: Mars revolutions per kalpa (Mahasiddhanta 2.7)', () => {
  assert.equal(decode('mathathamagagalabhananuna', { variant: 'aryabhata_ii' }).number, '57753334000');
});

test('pi value agrees with pi * 10^17 correctly rounded', () => {
  // pi = 3.14159265358979323846...; pi * 10^17 = 314159265358979323.846 -> rounds to ...324
  assert.equal(decode('bhadrāmbudhisiddhajanmagaṇitaśraddhā sma yad bhūpagīḥ').number, String(314159265358979324n));
});

test('melakarta numbers from raga names', () => {
  assert.equal(melakarta('dhīraśaṅkarābharaṇam'), 29);
  assert.equal(melakarta('mecakalyāṇi'), 65);
  assert.equal(melakarta('māyāmāḷavagauḷa'), 15);
  assert.equal(melakarta('kharaharapriyā'), 22);
  assert.equal(melakarta('hanumatoḍi'), 8);
});

test('documented exception: Simhendramadhyamam (strict rule 87, tradition 57)', () => {
  assert.equal(melakarta('siṃhendramadhyamam'), 87);
});

test('vowelless consonants are not counted', () => {
  assert.equal(decode('yad').number, '1');
  assert.equal(decode('यद्').number, '1');
});

test('unconfirmed letter ḷa is reported, not guessed', () => {
  const r = decode('ḷa');
  assert.equal(r.number, null);
  assert.equal(r.warnings.length, 1);
});

test('encoding round-trips for many numbers and every choice of syllable', () => {
  for (let n = 0; n <= 3000; n++) {
    const opts = encodeOptions(String(n));
    for (let pick = 0; pick < 4; pick++) {
      const { iast, deva } = encodeWith(String(n), opts.map(() => pick));
      assert.equal(decode(iast).number, String(n), `iast ${iast}`);
      assert.equal(decode(deva).number, String(n), `deva ${deva}`);
    }
  }
});

test('number of encodings of 31415 with classical consonants', () => {
  // digits 5,1,4,1,3 from units: 4*4*4*4*4
  assert.equal(countEncodings('31415'), 1024n);
});

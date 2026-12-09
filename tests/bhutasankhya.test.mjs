import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { decode } from '../site/engine/bhutasankhya.js';
import * as A from '../site/engine/astronomy.js';

// Every number in the yaml: decode the word list read from the 1859 print and compare with the stated value.
const yaml = readFileSync(new URL('../sources/astronomy/ss_verses.yaml', import.meta.url), 'utf8');
const entries = [...yaml.matchAll(/\{words: \[([^\]]+)\], value: (\d+)\}/g)].map((m) => [m[1].split(',').map((s) => s.trim()), Number(m[2])]);

test('word-numerals in SS 1.29-47 and 2.34-37 decode to the stated values', () => {
  assert.ok(entries.length >= 40, String(entries.length));
  for (const [words, value] of entries) assert.equal(decode(words), value, words.join('-'));
});

test('the printed verses give exactly the numbers the engine uses', () => {
  const R = A.SS_REVOLUTIONS;
  assert.equal(decode(['khacatushka', 'rada', 'arnava']), R.sun);
  assert.equal(decode(['rasa', 'agni', 'tri', 'tri', 'ishu', 'sapta', 'bhudhara', 'margana']), R.moon);
  assert.equal(decode(['dasra', 'tri', 'ashta', 'rasa', 'anka', 'akshi', 'locana']), R.mars);
  assert.equal(decode(['shunya', 'rtu', 'kha', 'adri', 'tri', 'anka', 'naga', 'indu']), R.mercurySighra);
  assert.equal(decode(['kha', 'dasra', 'akshi', 'veda', 'shat', 'vahni']), R.jupiter);
  assert.equal(decode(['shat', 'sapta', 'tri', 'yama', 'ashvi', 'kha', 'bhudhara']), R.venusSighra);
  assert.equal(decode(['bhujanga', 'shat', 'panca', 'rasa', 'veda', 'nishakara']), R.saturn);
  assert.equal(decode(['agni', 'shunya', 'ashvi', 'vasu', 'sarpa', 'arnava']), R.moonApogee);
  assert.equal(-decode(['vasu', 'agni', 'yama', 'ashvi', 'shikhi', 'dasra']), R.moonNode);
  assert.equal(decode(['vasu', 'dvi', 'ashta', 'adri', 'rupa', 'anka', 'sapta', 'adri', 'tithi']), A.SS_CIVIL_DAYS);
  assert.equal(decode(['ashta', 'akshi', 'vasu', 'adri', 'tri', 'dvi', 'dvi', 'ashta', 'shara', 'indu']), A.SS_SIDEREAL_DAYS);
  assert.equal(decode(['khacatushka', 'yama', 'adri', 'agni', 'shara', 'randhra', 'nishakara']) + 1296000 + 864000, A.MAHAYUGAS_TO_KALI * 4320000);
});

test('SS 2.17-22 (print pp. 68-69): the 24 sines decode to the engine table, except one printed variant', () => {
  const sines = [...yaml.slice(yaml.indexOf('sines:')).matchAll(/\{words: \[([^\]]+)\], value: (\d+)\}/g)].slice(0, 24).map((m) => decode(m[1].split(',').map((s) => s.trim())));
  assert.equal(sines.length, 24);
  const diffs = sines.map((v, i) => [i + 1, v, A.SS_SINES[i + 1]]).filter(([, v, e]) => v !== e);
  assert.deepEqual(diffs, [[18, 3178, 3177]]); // print: naaga (8); Burgess: 3177
});

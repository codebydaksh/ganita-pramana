// Checks that the syllable lists written by hand in the Lean file are exactly what the
// JavaScript parser produces from the sourced verse text. This ties the Lean theorems to
// the same reading of the verse that the website shows.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { segment } from '../site/engine/katapayadi.js';

const LEAN_NAME = {
  k: 'ka', kh: 'kha', g: 'ga', gh: 'gha', 'ṅ': 'nga', c: 'ca', ch: 'cha', j: 'ja', jh: 'jha', 'ñ': 'nya',
  'ṭ': 'tta', 'ṭh': 'ttha', 'ḍ': 'dda', 'ḍh': 'ddha', 'ṇ': 'nna', t: 'ta', th: 'tha', d: 'da', dh: 'dha', n: 'na',
  p: 'pa', ph: 'pha', b: 'ba', bh: 'bha', m: 'ma', y: 'ya', r: 'ra', l: 'la', v: 'va', 'ś': 'sha', 'ṣ': 'ssa',
  s: 'sa', h: 'ha',
};

function toLean(aksaras) {
  const items = aksaras.map((a) => {
    if (a.kind === 'vowel') return '.vowel';
    const cl = a.cluster.map((c) => `.${LEAN_NAME[c.name]}`).join(', ');
    return `.${a.kind} [${cl}]`;
  });
  return `[${items.join(', ')}]`;
}

const lean = readFileSync(new URL('../lean/GanitaPramana/Katapayadi.lean', import.meta.url), 'utf8');

function leanDef(name) {
  const m = lean.match(new RegExp(`def ${name} : List Aksara :=([\\s\\S]*?)\\n\\n`));
  assert.ok(m, `definition ${name} not found`);
  return m[1].replace(/\s+/g, ' ').trim();
}

test('Lean piVerse matches the parsed Devanagari verse (Sadratnamala 4.2)', () => {
  assert.equal(leanDef('piVerse'), toLean(segment('भद्राम्बुधिसिद्धजन्मगणितश्रद्धा स्म यद् भूपगीः')));
});

test('Lean narayaniyam matches the parsed Devanagari phrase', () => {
  assert.equal(leanDef('narayaniyam'), toLean(segment('आयुरारोग्यसौख्यम्')));
});

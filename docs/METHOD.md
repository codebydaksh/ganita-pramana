# Method and source policy

## Sources
- Cite the edition or paper and the mathematical rule or value used. Include verse text and transliteration only when appropriate for redistribution; a citation may replace a textual excerpt.
- Primary editions and peer-reviewed papers are preferred. A secondary source (for example an
  encyclopedia) is allowed only when marked `secondary`, and must be replaced before the module is final.
- Translations marked `translation_ours` are ours; they never replace the cited edition.
- When the sources disagree or are silent, the module says so on the page and in code
  (for example: the value of ḷa, the treatment of kṣa). We do not guess.

## Code
- Implement the rule as the text states it. Modern conveniences go in clearly separated helpers.
- One engine per module in `site/engine/`, used by both the website and the tests.

## Checks
- Mathematical claims: Lean 4. Prefer core Lean (no Mathlib) so `lake build` is quick to reproduce;
  use narrow Mathlib imports where helpful.
- Hand-written data inside Lean files is cross-checked against the parser by `tests/lean-bridge.test.mjs`.
- Astronomical claims: scored against JPL ephemerides / NASA catalogues, with the error reported.

## Claims of novelty
- No "first" or "new" claim is published without a written priority search (papers, Mathlib,
  Lean Zulip, GitHub) saved in `docs/priority/<module>.md`.

## Review
- Distinguish checked numerical and formal results from provisional historical and linguistic readings.
  Record independent language review when it has occurred; do not claim review that is pending.

## Redistribution

- The project licenses its original software under MIT and original documentation under
  CC BY 4.0. These grants do not cover third-party publications, modern editorial text,
  translations, external data or other material for which the project does not hold rights.
- Cite ancient works and their consulted editions. The age of an underlying work does not
  establish the rights status of every later edition, translation or electronic transcription.
- The Takao Hayashi GRETIL electronic text is identified by the provider as CC BY-NC-SA 4.0:
  https://www.gretil.uni-goettingen.de/gretil/corpustei/transformations/html/sa_brahmagupta-brAhmasphuTasiddhAnta.htm.
  Its electronic transcription is cited, not distributed as project text.
- Eclipse catalogue data are attributed to Fred Espenak and Jean Meeus, with the NASA
  credit requested for reproduction. Eclipse Predictions by Fred Espenak, NASA's GSFC.
  See https://eclipse.gsfc.nasa.gov/eclipse.html.
- Full scans and third-party publications are not distributed. Unverified modern-edition
  quotations or reconstructed passages are omitted in favor of citations and mathematical descriptions.

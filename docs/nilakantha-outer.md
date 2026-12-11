# Nīlakaṇṭha: Mars, Jupiter and Saturn, and the Tantrasaṅgraha sine table (engine candidate)

Status: Sprint 2 R2 candidate (stages 1–4): engines, tests, page section (`site/nilakantha/index.html#outer`) and
validation generator. The Mercury/Venus model in `nilakantha.js` and its outputs are unchanged (one comment revised).
JavaScript reconstruction; not formally verified.

Edition: K. Ramasubramanian and M. S. Sriram, *Tantrasaṅgraha of Nīlakaṇṭha Somayājī*, Springer/HBA 2011, ISBN 978-0-85729-035-9
(R-S). Printed page numbers are given throughout.

## Files

- `site/engine/tantrasangraha-sine.js`: sine layers.
- `site/engine/nilakantha-outer.js`: outer planets and latitudes.
- `tests/tantrasangraha-sine.test.mjs` and `tests/nilakantha-outer.test.mjs`.
- `tools/validate-nilakantha-outer.mjs`: validation generator (section 6).

## 1. Sine layers, kept separate

| Layer | What | Arithmetic | Source |
|---|---|---|---|
| exact | J₁ = Δ₁ = 224′50″; Δᵢ₊₁ = Δᵢ − Jᵢ/233½; Jᵢ₊₁ = Jᵢ + Δᵢ₊₁ | exact rationals (BigInt) | TS 2.3b–5, p. 56 |
| printed | R-S Table 2.1 "From TS" column, transcribed | integers (′, ″) | p. 64 |
| H1 | linear interpolation in the table, Jᵢ + r(Jᵢ₊₁ − Jᵢ)/225, and its reverse | floating point | TS 2.2, p. 54 |
| H2 | from the nearest tabular point with D = 13751/(2d): J ± (2/D)(kotijyā ∓ J/D) | floating point; forward only; discontinuous | TS 2.10–13, pp. 64–67 (eqs. 2.39–2.48) |
| M | R·sin, R·asin with R = 3438′ | floating point | modern substitute |

- **Oracle results.** The exact recursion, rounded to the nearest second, reproduces all 24 printed "From TS" values.
  The Laghu-vivṛti variant (J₁ = 224′50″22‴, divisor 233 + 32/60, p. 60), truncated to thirds, reproduces the printed LV
  column except at three entries:
  - J₁: printed 224′50″21‴, while the LV text itself states 22‴;
  - J₄: printed 887′45″17‴, rule 889′45″17‴;
  - J₁₃: printed 2585′38″37‴, rule 2584′38″37‴.

  The leading figures are **arcminutes**. The printed table is quoted, not corrected.
- **Radius and J₂₄.** Two values of J₂₄ are kept apart: the **printed** 3437′27″ (`TS_J24_PRINTED`, rounded to the
  second) and the **exact** rational result of the recursion (`TS_J24_EXACT`, 3437.45290′, about 0.17″ above the printed
  value; it rounds to it). The trijyā in the formulas is 3438′ (p. 53: 21600/2π). Neither J₂₄ equals it; the mismatch is
  kept. The H1 reverse rejects any value above the J₂₄ of the table in use ('printed' or 'exact'), including 3438.
- **Domains.** The H1 reverse accepts |v| ≤ J₂₄ and the M inverse accepts |v| ≤ R(1 + 10⁻¹²). Values outside are rejected
  with a RangeError, never clamped. The 10⁻¹² margin covers floating-point rounding only. The forward functions of every
  layer reduce the arc modulo 360° before any further arithmetic, so every finite input (including `Number.MAX_VALUE`)
  gives a finite result; in R1 the M layer converted to radians first and returned NaN for `Number.MAX_VALUE`, and
  `rcosH1` added 90° before reducing (for huge inputs x + 90 = x). Both are fixed in R2.
- **H2.** Forward only, and not a planetary layer. Selection: the nearest tabular point; at an exact midpoint
  (112½′ from both) the **lower** point (`H2_SELECTION`; a convention, the text says "on either side").
  `rsinH2FromPoint(arc, i)` evaluates from a chosen point. **H2 is not globally continuous**: at every midpoint
  225(i + ½)′ the value from point i + 1 is lower than the value from point i. With the printed table the 24 jumps lie
  between −0.0124′ and −0.0458′; the largest is −0.045847′ at 43.125° (between points 11 and 12). With the exact table
  they lie between −0.0216′ and −0.0338′. Because every jump is downward, H2 is also **not monotonic** there, and an
  inverse of H2 need not be unique. Nothing is smoothed. No numerical inverse of H2 is implemented.
- **Accuracy against the true sine** (radius 10800/π). This is an observation, not a property of the text. H1 is off by at
  most about 2.12′: interpolation sag of about 1.84′ near 90°, plus the table offset. H2 is off by at most about 0.30′,
  limited by the table itself.

### 1a. Inverse procedures, kept distinct

Four different things are easily confused. Only the first is used by the planetary engine (layer H1); the M layer uses
`Math.asin`.

| Procedure | Function | What it is | Source |
|---|---|---|---|
| reverse of H1 | `arcH1` | linear interpolation in the table read backwards | TS 2.2 "viparyayāt", p. 54 |
| TS 2.14 | `arcTS214`, `arcTS214Detail` | arc difference = 2R / cheda, cheda = (koṭijyā + koṭijyāᵢ)/(jyā − Jᵢ), from the tabular jyā nearest the given one | TS 2.14, R-S §2.6, pp. 68–70 (eqs. 2.55–2.61; Laghu-vivṛti explanation p. 70) |
| TS 2.37 iteration | `arcAvisesa` | D₁ = l³/(6R²), Dₖ = (l + Dₖ₋₁)³/(6R²) until unchanged; arc = l + D; R² = 11818103 (TS 2.38) | TS 2.37, R-S §2.15, pp. 90–93 (eqs. 2.99–2.103, aviśeṣa-karma in Laghu-vivṛti) |
| TS 2.38–39 table | `SMALL_ARC_TABLE_PRINTED`, `smallArcLookup` | 24 jyās at which cāpa − jyā = 1″, 2″, … 24″ | R-S Table 2.2, p. 94; use explained p. 95 |
| inverse of H2 | none | not implemented | — |

Read from the supplied page images of printed pp. 68–70 and 90–96. Notes:

- **TS 2.14.** Two separate facts. (i) Exact trigonometric identity, for true sines and cosines:
  2R(sin θ − sin θ₀)/(cos θ + cos θ₀) = 2R tan(δ/2), δ = θ − θ₀. (ii) Approximation: the rule takes this quantity as the
  arc difference Rδ. That step is not exact: 2R tan(δ/2) − Rδ = Rδ³/12 + O(δ⁵), at most about 0.01′ for |δ| ≤ 112½′.
  In practice the error of the procedure comes mainly from the table. The verse does not say
  how the koṭijyā of the given jyā is found; the code uses √(R² − jyā²) with R = 3438 (the relation of eq. 2.53). This
  is an **assumption**. Against modern arcs, for inputs 3438 sin θ sampled every 0.01°, the largest error is 0.72′ for
  0–60°. It grows to tens of minutes near 90°, because there 3438′ meets J₂₄ = 3437′27″ (sampled, not a bound).
- **Aviśeṣa iteration.** The stopping rule "until the result no longer differs" is implemented as a modern tolerance
  (10⁻⁹′). The rule is meant for small arcs ("alpa-dhanus": cara, doḥphala). Four things are distinct:
  - existence: a nonnegative fixed point exists if and only if jyā ≤ (2/3)√(2S) ≈ 3241.139′, with S = 11818103
    (about 70.517° for jyā = 3438 sin θ);
  - convergence: below and at the threshold the iteration increases monotonically to the smaller fixed point; above it,
    it increases without bound;
  - the finite iteration limit: the default `maxIter` = 100 makes the code throw for 70° (253 iterations needed), even
    though a fixed point exists there;
  - accuracy: sampled error against modern arcs, inputs 3438 sin θ, is 0.05′ at 10°, 1.4′ at 30°, 12′ at 45°.
- **Table 2.2.** Transcribed as printed, including "286 60" and "304 60". In every row the textual cāpa equals the jyā plus
  i″. Applied to each printed jyā, the aviśeṣa iteration returns the listed i″ to within 0.01″. The textual **cāpa**
  matches the cube root of i·11818103/10 to within 0–2.1″. R-S eqs. 2.106–2.108 and their translation instead identify
  that cube root with the **jyā**, while R-S's own "computed cāpa" column equals the cube root itself. This
  inconsistency in the edition is recorded, not resolved. The look-up is applied only to a jyā equal (within ½″) to a
  listed value, as the commentary describes; no rule for values in between is sourced, so none is implemented.

## 2. Outer planets (TS 2.60–2.67, pp. 119–124)

Inputs:
- the mean planet θ₀;
- the mandocca θ_m (Table 1.8, p. 46: Mars 127°, Jupiter 172°, Saturn 240°);
- the śīghrocca θ_s, which is the mean Sun.

Manda ratio r₀/R, with s = |Rsin κ|/R (vv. 61–62; eqs. 2.170–2.172):
- Saturn 39/320;
- Mars (7 + s)/39;
- Jupiter (7 + s)/82.

Śīghra ratio r_s/R (vv. 63–64; eqs. 2.182–2.184):
- Mars (53 − 2s)/80;
- Jupiter (16 − s)/80;
- Saturn (9 − s)/80.

Manda arc: −arc((r₀/R)·Rsin(x − θ_m)) (eq. 2.169).

Śīghra arc: −arc(R·b/K_s), where b = (r_s/R)·Rsin σ, c = (r_s/R)·Rcos σ, and K_s = √((R + c)² + b²) with the **trijyā** R
(p. 124).

Steps:
1. P₁ = θ₀ + ½ manda(θ₀)
2. P₂ = P₁ + ½ śīghra(P₁)
3. P₃ = θ₀ + manda with anomaly P₂ − θ_m
4. P = P₃ + śīghra(P₃)

**Step-3 radius (open question A3).** Both readings are computed and must be passed explicitly:
- reading `a`: the radius uses |Rsin(P₂ − θ_m)|;
- reading `b`: the radius uses |Rsin(θ₀ − θ_m)|.

Saturn's radius is constant, so the two coincide for Saturn. The choice is not made by fitting.

Arithmetic, honestly stated:
- Mean longitudes for an integer ahargana are exact rationals, θ₀ = 360·frac(rev·A/1577917500) + dhruva, converted to a Number once.
- Every later quantity, including the hypotenuse and inverse sine, is floating point.
- The four-step calculation as a whole is not exact.

## 3. Latitude (TS 7.4b–7.6, pp. 391–394)

β = β_max · Rsin(P₃ − θ_n) / K_s. Here P₃ is the manda-sphuṭa (step 3), K_s is the final śīghra hypotenuse, and:

| | Mars | Jupiter | Saturn |
|---|---|---|---|
| node θ_n | 40° | 80° | 100° |
| β_max | 90′ | 60′ | 120′ |

R-S p. 392 prose prints "19" for Mars's β_max; the verse and Table 7.1 give 90′.

## 4. Epoch constants (Table 1.7, p. 45)

All signs are positive except Mercury, −36′. The R-S English says 36 *seconds*, but the Sanskrit has *liptikā*
(minutes) and Table 1.7 prints 36′. History: these signs were first fitted in this project to the 1500 sky, later checked
against Table 1.7 (10 December 2026), and all agree. `nilakantha-outer.js` holds exact rational copies, tested equal to
`TS_DHRUVA`.

## 5. Worked example (tested)

Ahargana A = 1680548. Mean longitudes, exact: Sun 74249280/210389°; Mars 25232367559/315583500°.

| Case | P | K_s (′) | β |
|---|---|---|---|
| Mars, H1, a | 55°27′45″ | 3844.56 | 1.0260° |
| Mars, H1, b | 55°20′40″ | 3850.04 | 1.0221° |
| Jupiter, H1, a | 326°48′25″ | 4022.76 | −0.7535° |
| Saturn, H1, a = b | 33°59′15″ | 3698.66 | −1.6420° |

The full twelve-case table is in `tests/nilakantha-outer.test.mjs`.

## 6. Validation (stage 4)

Generator: `node tools/validate-nilakantha-outer.mjs` (run from the repository root; it writes to the console). The
same summary is computed in the browser on the page.

**Reference.** JPL "Approximate Positions of the Planets" Keplerian elements as implemented in `astronomy.js`. These are
**not** JPL Horizons ephemerides, and their nominal heliocentric error figures are not bounds for geocentric longitude or
latitude. The reference positions are apparent geocentric positions on the ecliptic of date, including light time,
aberration and nutation. They are made sidereal with the Lahiri (true) ayanāṃśa, which is a convention and not
Nīlakaṇṭha's zero point. A direct Horizons dataset was not added: the Horizons service is not reachable from the
build environment. It would mean an acquisition step outside this sprint, and would still need a stated conversion to
the sidereal frame.

**Dates and time.** 120 dates, 6.1 days apart, spanning 725.9 days (about two years), starting 1 January 1450, 1500 and
1550 at 00:00 UT. The calendar is Julian before 15 October 1582. The ahargaṇa uses UT and the TS convention of
`nilakantha.js` (Kali epoch JD 588465.5, the day counted from sunrise at Laṅkā, Ujjain meridian 75°46′ E). The reference
uses TT = UT + ΔT (`jdTTfromUT`).

**Wrap-around.** Every longitude difference is reduced to (−180°, 180°] before it is squared or compared.

**Frame-independent checks.**
- F1: longitude error with the window mean removed. This is insensitive to any constant offset between the two
  zodiacs; the mean itself is reported.
- F2: error of the motion over each 6.1-day step.
- F3: latitude error, which does not depend on the longitude origin.
- F4: direct separation of readings a and b, and of layers H1 and M; both sides are in the same frame.

Longitude and latitude are always reported separately.

Selected results (layer H1, reading a unless stated; degrees; sampled values, **not** bounds for other dates):

| | Window | lon RMS a / b | lon max (a) | F1 centred RMS | F2 step RMS | F3 lat RMS / max | F4 a−b RMS / max |
|---|---|---|---|---|---|---|---|
| Mars | 1450 | 1.519 / 1.535 | 2.718 | 0.840 | 0.071 | 0.878 / 2.537 | 0.0982 / 0.246 |
| Mars | 1500 | 1.148 / 1.178 | 2.223 | 1.055 | 0.103 | 0.381 / 0.925 | 0.1377 / 0.367 |
| Mars | 1550 | 1.057 / 1.039 | 2.906 | 0.831 | 0.110 | 0.372 / 0.943 | 0.1651 / 0.390 |
| Jupiter | 1450 | 0.714 / 0.721 | 1.085 | 0.207 | 0.039 | 0.117 / 0.195 | 0.0173 / 0.040 |
| Jupiter | 1500 | 0.319 / 0.324 | 0.710 | 0.258 | 0.039 | 0.329 / 0.427 | 0.0129 / 0.025 |
| Jupiter | 1550 | 0.489 / 0.491 | 0.815 | 0.202 | 0.030 | 0.099 / 0.213 | 0.0176 / 0.034 |
| Saturn | 1450 | 1.912 (a = b) | 2.264 | 0.239 | 0.033 | 0.556 / 0.613 | 0 / 0 |
| Saturn | 1500 | 2.240 (a = b) | 2.589 | 0.191 | 0.032 | 0.243 / 0.365 | 0 / 0 |
| Saturn | 1550 | 0.610 (a = b) | 0.957 | 0.168 | 0.031 | 0.440 / 0.524 | 0 / 0 |

The two readings' predictions differ by up to about 0.39° for Mars. Their aggregate errors against this reference are
similar, so the comparison does **not** resolve the textual question. That is a statement about these windows and this
reference; it does not claim that modern data could never separate the readings. For Saturn most of the longitude
error is a constant offset: F1 is far below the raw RMS. For Mars it is not. H1 against M (same reading) differs by at
most 0.037° in longitude and 0.008° in latitude in these samples.

## 7. Limitations

- The JavaScript is not formally verified. The worked example is a regression value from this implementation, not an
  external oracle.
- A3 is unresolved. A1 (Saturn's 9, reading *guru-mandayoḥ*) and the *liptikā* reading await a Sanskritist.
- H2 is forward only, discontinuous at its midpoints, and not a planetary layer. The historical inverse procedures
  (TS 2.14, TS 2.37–39) are implemented as separate functions and are not used by the planetary engine. TS 2.14 relies
  on one stated assumption (the koṭijyā of the given jyā).
- The ahargana domain [0, 3 000 000] is practical, not historical.
- The reference is approximate (JPL elements, not Horizons). Its own error in the fifteenth century is not separated
  from the model's. All maxima are sampled maxima.

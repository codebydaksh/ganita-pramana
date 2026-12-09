/-
Module 1: Katapayadi (Sadratnamala definition)
Author: codebydaksh

Source rule (Sadratnamala, Sankara Varman 1819; see sources/katapayadi/sources.yaml):
  नञावचश्च शून्यानि संख्याः कटपयादयः। मिश्रे तूपान्त्यहल् संख्या न च चिन्त्यो हलस्वरः॥
  na, ña and independent vowels are 0; the consonants from ka, ṭa, pa, ya give 1-9;
  in a conjunct the consonant just before the vowel counts; a vowelless consonant is ignored.
  Digits are read right to left: the first syllable is the units digit.

Core Lean 4 only (no Mathlib), so anyone can reproduce with `lake build`.

What is proved here:
  * the digit table, as data;
  * the Sadratnamala pi verse decodes to 314159265358979324;
  * the Narayaniyam phrase decodes to the Kali day 1712210 (Sarma 2012);
  * Melakarta examples;
  * every natural number has an encoding, and decoding inverts our encoder;
  * the system is many-to-one (different syllables, same number).
-/

namespace GanitaPramana.Katapayadi

/-- The 33 classical consonants of the system (ḷa is left out: its value is not yet sourced). -/
inductive Cons where
  | ka | kha | ga | gha | nga
  | ca | cha | ja | jha | nya
  | tta | ttha | dda | ddha | nna
  | ta | tha | da | dha | na
  | pa | pha | ba | bha | ma
  | ya | ra | la | va | sha | ssa | sa | ha
  deriving DecidableEq, Repr

/-- Digit table (Sarma 2012, pp. 39-40). Names: tta = ṭa, dda = ḍa, nna = ṇa, nga = ṅa,
nya = ña, sha = śa, ssa = ṣa. -/
def Cons.value : Cons → Nat
  | .ka => 1 | .kha => 2 | .ga => 3 | .gha => 4 | .nga => 5
  | .ca => 6 | .cha => 7 | .ja => 8 | .jha => 9 | .nya => 0
  | .tta => 1 | .ttha => 2 | .dda => 3 | .ddha => 4 | .nna => 5
  | .ta => 6 | .tha => 7 | .da => 8 | .dha => 9 | .na => 0
  | .pa => 1 | .pha => 2 | .ba => 3 | .bha => 4 | .ma => 5
  | .ya => 1 | .ra => 2 | .la => 3 | .va => 4 | .sha => 5 | .ssa => 6 | .sa => 7 | .ha => 8

/-- A syllable (akṣara): an independent vowel, a consonant cluster with a vowel,
or a cluster with no vowel. -/
inductive Aksara where
  | vowel
  | cv (cluster : List Cons)
  | bare (cluster : List Cons)

/-- The digit a syllable carries, if any. -/
def Aksara.digit? : Aksara → Option Nat
  | .vowel => some 0
  | .cv cs => cs.getLast?.map Cons.value
  | .bare _ => none

/-- Right-to-left reading: the head of the list is the units digit. -/
def fromDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * fromDigits ds

def decode (l : List Aksara) : Nat := fromDigits (l.filterMap Aksara.digit?)

/-! ## Sourced examples -/

/-- Sadratnamala 4.2: bha-drā-mbu-dhi-si-ddha-ja-nma-ga-ṇi-ta-śra-ddhā sma ya-d bhū-pa-gīḥ -/
def piVerse : List Aksara :=
  [.cv [.bha], .cv [.da, .ra], .cv [.ma, .ba], .cv [.dha], .cv [.sa], .cv [.da, .dha],
   .cv [.ja], .cv [.na, .ma], .cv [.ga], .cv [.nna], .cv [.ta], .cv [.sha, .ra],
   .cv [.da, .dha], .cv [.sa, .ma], .cv [.ya], .bare [.da], .cv [.bha], .cv [.pa], .cv [.ga]]

/-- The circumference of a circle of diameter 10^17, as stated by Sankara Varman. -/
theorem pi_verse : decode piVerse = 314159265358979324 := by decide

/-- Nārāyaṇīyam closing phrase: ā-yu-rā-ro-gya-sau-khya-m -/
def narayaniyam : List Aksara :=
  [.vowel, .cv [.ya], .cv [.ra], .cv [.ra], .cv [.ga, .ya], .cv [.sa], .cv [.kha, .ya], .bare [.ma]]

/-- Kali day count 17,12,210 (Sarma 2012, p. 40 n. 8). -/
theorem narayaniyam_date : decode narayaniyam = 1712210 := by decide

/-- naṭanara = 2010 and rāghavāya = 1442 (Sarma 2012, pp. 40, 47). -/
theorem natanara : decode [.cv [.na], .cv [.tta], .cv [.na], .cv [.ra]] = 2010 := by decide
theorem raghavaya : decode [.cv [.ra], .cv [.gha], .cv [.va], .cv [.ya]] = 1442 := by decide

/-- Melakarta numbers from the first two syllables of the raga name. -/
theorem mela_dhirasankarabharanam : decode [.cv [.dha], .cv [.ra]] = 29 := by decide
theorem mela_mecakalyani : decode [.cv [.ma], .cv [.ca]] = 65 := by decide
theorem mela_mayamalavagaula : decode [.cv [.ma], .cv [.ya]] = 15 := by decide
theorem mela_kharaharapriya : decode [.cv [.kha], .cv [.ra]] = 22 := by decide

/-! ## General facts -/

/-- Many-to-one: different syllables can carry the same number. -/
theorem not_injective : decode [.cv [.ka]] = decode [.cv [.ya]] ∧ Cons.ka ≠ Cons.ya := by decide

/-- One representative consonant per digit. -/
def repDigit : Nat → Cons
  | 0 => .na | 1 => .ka | 2 => .kha | 3 => .ga | 4 => .gha
  | 5 => .ma | 6 => .ca | 7 => .sa | 8 => .ja | _ => .dha

theorem repDigit_value : ∀ m, m < 10 → (repDigit m).value = m := by decide

theorem repDigit_mod (n : Nat) : (repDigit (n % 10)).value = n % 10 :=
  repDigit_value (n % 10) (Nat.mod_lt n (by decide))

/-- Encoder with fuel (structural recursion): units digit first. -/
def encodeAux : Nat → Nat → List Aksara
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else .cv [repDigit (n % 10)] :: encodeAux f (n / 10)

def encode (n : Nat) : List Aksara := if n = 0 then [.cv [.na]] else encodeAux n n

theorem decode_cons_cv (c : Cons) (l : List Aksara) :
    decode (.cv [c] :: l) = c.value + 10 * decode l := rfl

theorem decode_encodeAux : ∀ f n : Nat, n ≤ f → decode (encodeAux f n) = n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have hn : n = 0 := by omega
    subst hn
    simp [encodeAux, decode, fromDigits]
  | succ k ih =>
    intro n h
    by_cases hn : n = 0
    · subst hn
      simp [encodeAux, decode, fromDigits]
    · have hk : n / 10 ≤ k := by omega
      have hstep : encodeAux (k + 1) n = .cv [repDigit (n % 10)] :: encodeAux k (n / 10) := by
        simp [encodeAux, hn]
      rw [hstep, decode_cons_cv, ih (n / 10) hk, repDigit_mod]
      omega

/-- Decoding inverts the encoder: every natural number has a Katapayadi encoding. -/
theorem decode_encode (n : Nat) : decode (encode n) = n := by
  by_cases hn : n = 0
  · subst hn
    rfl
  · rw [encode, ite_eq_right hn]
    exact decode_encodeAux n n (Nat.le_refl n)

theorem every_number_encodable (n : Nat) : ∃ l : List Aksara, decode l = n :=
  ⟨encode n, decode_encode n⟩

end GanitaPramana.Katapayadi

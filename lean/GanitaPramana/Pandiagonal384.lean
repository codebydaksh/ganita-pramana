/-
Module 9: Narayana's count. There are exactly 384 pandiagonal magic squares of order 4 with entries 1..16
(Ganitakaumudi, ch. 14; Narayana states 384).
Author: codebydaksh

A square s (s i j, row i, column j, numbered 0..3) is pandiagonal magic if all 4 rows, 4 columns,
4 broken diagonals s i (i + d) and 4 broken anti-diagonals s i (d - i) (indices mod 4) add up to 34;
its entries are 1..16 if every entry lies between 1 and 16 and no two cells hold the same number.

Proof (version 2; version 1 made the kernel check 44,000 cases and was stopped after 2 hours):
  * `determined`: the 16 line equations force every entry from s 0 0, s 0 1, s 0 2 and s 3 3 (`param`).
  * `shift`: moving a square around the torus keeps it pandiagonal magic, so every square is a shift of
    one with 1 in the top-left corner (`exists_one`: some cell holds 1).
  * `good1_eq`: the kernel checks the 3,000 or so candidates with 1 in the corner and finds exactly 24
    (`decide +kernel`, no `native_decide`).
  * `count_384`: the 16 shifts of these 24 are 384 distinct squares, and they are all of them.
Added 2026-12-08; subsequently compiled successfully.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace GanitaPramana.Pandiagonal384

abbrev Sq := Fin 4 → Fin 4 → ℤ

/-- Rows, columns, broken diagonals s i (i + d), broken anti-diagonals s i (d - i): all equal 34. -/
abbrev Pan (s : Sq) : Prop :=
  s 0 0 + s 0 1 + s 0 2 + s 0 3 = 34 ∧ s 1 0 + s 1 1 + s 1 2 + s 1 3 = 34 ∧
  s 2 0 + s 2 1 + s 2 2 + s 2 3 = 34 ∧ s 3 0 + s 3 1 + s 3 2 + s 3 3 = 34 ∧
  s 0 0 + s 1 0 + s 2 0 + s 3 0 = 34 ∧ s 0 1 + s 1 1 + s 2 1 + s 3 1 = 34 ∧
  s 0 2 + s 1 2 + s 2 2 + s 3 2 = 34 ∧ s 0 3 + s 1 3 + s 2 3 + s 3 3 = 34 ∧
  s 0 0 + s 1 1 + s 2 2 + s 3 3 = 34 ∧ s 0 1 + s 1 2 + s 2 3 + s 3 0 = 34 ∧
  s 0 2 + s 1 3 + s 2 0 + s 3 1 = 34 ∧ s 0 3 + s 1 0 + s 2 1 + s 3 2 = 34 ∧
  s 0 0 + s 1 3 + s 2 2 + s 3 1 = 34 ∧ s 0 1 + s 1 0 + s 2 3 + s 3 2 = 34 ∧
  s 0 2 + s 1 1 + s 2 0 + s 3 3 = 34 ∧ s 0 3 + s 1 2 + s 2 1 + s 3 0 = 34

/-- Entries 1..16, each once: in range, and distinct cells hold distinct numbers. -/
abbrev IsPerm (s : Sq) : Prop :=
  (∀ i j, 1 ≤ s i j ∧ s i j ≤ 16) ∧ ∀ i j i' j', s i j = s i' j' → i = i' ∧ j = j'

/-! ### The 16 entries as a list -/

def pairs : List (Fin 4 × Fin 4) := List.product (List.finRange 4) (List.finRange 4)

def cells (s : Sq) : List ℤ := pairs.map fun p => s p.1 p.2

theorem mem_pairs (p : Fin 4 × Fin 4) : p ∈ pairs := by
  obtain ⟨a, b⟩ := p
  exact List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩

theorem pairs_nodup : pairs.Nodup := (List.nodup_finRange 4).product (List.nodup_finRange 4)

theorem isPerm_iff (s : Sq) :
    IsPerm s ↔ (∀ v ∈ cells s, 1 ≤ v ∧ v ≤ 16) ∧ (cells s).Nodup := by
  rw [cells, List.nodup_map_iff_inj_on pairs_nodup]
  constructor
  · rintro ⟨hr, hi⟩
    refine ⟨fun v hv => ?_, fun x _ y _ e => ?_⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
      exact hr p.1 p.2
    · obtain ⟨h1, h2⟩ := hi x.1 x.2 y.1 y.2 e
      exact Prod.ext h1 h2
  · rintro ⟨hr, hi⟩
    refine ⟨fun i j => hr _ (List.mem_map.mpr ⟨(i, j), mem_pairs _, rfl⟩), fun i j i' j' e => ?_⟩
    have := hi (i, j) (mem_pairs _) (i', j') (mem_pairs _) e
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-! ### Four entries determine the square -/

/-- The square with s 0 0 = a, s 0 1 = b, s 0 2 = c, s 3 3 = e that the line equations force. -/
def param (a b c e : ℤ) : Sq :=
  let d := 34 - a - b - c
  ![![a, b, c, d],
    ![(-a - b + c + d) / 2 + e, 17 - e, (a - b - c + d) / 2 + e, (a + 3 * b + c - d) / 2 - e],
    ![(a + b - c + d) / 2, (a + b + c - d) / 2, 17 - a, (a - b + c + d) / 2],
    ![b + c - e, -b + d + e, a + b - e, e]]

theorem determined (s : Sq) (h : Pan s) : s = param (s 0 0) (s 0 1) (s 0 2) (s 3 3) := by
  obtain ⟨r0, r1, r2, r3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3⟩ := h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [param] <;> omega

def sqOf (t : ℤ × ℤ × ℤ × ℤ) : Sq := param t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The same 16 entries as plain numbers (row by row), for a fast check. -/
def valsOf (t : ℤ × ℤ × ℤ × ℤ) : List ℤ :=
  let a := t.1; let b := t.2.1; let c := t.2.2.1; let e := t.2.2.2
  let d := 34 - a - b - c
  [a, b, c, d,
   (-a - b + c + d) / 2 + e, 17 - e, (a - b - c + d) / 2 + e, (a + 3 * b + c - d) / 2 - e,
   (a + b - c + d) / 2, (a + b + c - d) / 2, 17 - a, (a - b + c + d) / 2,
   b + c - e, -b + d + e, a + b - e, e]

theorem cells_sqOf (t : ℤ × ℤ × ℤ × ℤ) : cells (sqOf t) = valsOf t := rfl

/-- Fast check of a candidate: entries in range and distinct, then the 16 line sums. -/
def check (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide ((∀ v ∈ valsOf t, 1 ≤ v ∧ v ≤ 16) ∧ (valsOf t).Nodup ∧ Pan (sqOf t))

theorem check_iff (t : ℤ × ℤ × ℤ × ℤ) : check t = true ↔ IsPerm (sqOf t) ∧ Pan (sqOf t) := by
  rw [isPerm_iff, cells_sqOf]
  simp only [check, decide_eq_true_eq, and_assoc]

/-! ### Squares with 1 in the corner: the kernel finds 24 -/

def tuples1 : List (ℤ × ℤ × ℤ × ℤ) :=
  ((List.range 16).flatMap fun (b : ℕ) => (List.range 16).flatMap fun (c : ℕ) =>
    (List.range 16).map fun (e : ℕ) => ((1 : ℤ), (b : ℤ) + 1, (c : ℤ) + 1, (e : ℤ) + 1)).filter
    fun t => 1 ≤ 34 - t.1 - t.2.1 - t.2.2.1 ∧ 34 - t.1 - t.2.1 - t.2.2.1 ≤ 16

def good1 : List (ℤ × ℤ × ℤ × ℤ) := tuples1.filter check

/-- The 24 squares with 1 in the top-left corner, as (s 0 0, s 0 1, s 0 2, s 3 3). -/
def N24 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 8, 10, 4), (1, 8, 10, 6), (1, 8, 11, 4), (1, 8, 11, 7), (1, 8, 13, 6), (1, 8, 13, 7),
   (1, 12, 6, 4), (1, 12, 6, 10), (1, 12, 7, 4), (1, 12, 7, 11), (1, 12, 13, 10), (1, 12, 13, 11),
   (1, 14, 4, 6), (1, 14, 4, 10), (1, 14, 7, 6), (1, 14, 7, 13), (1, 14, 11, 10), (1, 14, 11, 13),
   (1, 15, 4, 7), (1, 15, 4, 11), (1, 15, 6, 7), (1, 15, 6, 13), (1, 15, 10, 11), (1, 15, 10, 13)]

/-- The kernel's search (about 3,000 candidates). -/
theorem good1_eq : good1 = N24 := by decide +kernel

/-! ### Moving a square around the torus -/

def shift (p : Fin 4 × Fin 4) (s : Sq) : Sq := fun i j => s (i + p.1) (j + p.2)

theorem shift_shift (p : Fin 4 × Fin 4) (s : Sq) : shift (-p.1, -p.2) (shift p s) = s := by
  funext i j
  simp [shift]

set_option maxHeartbeats 4000000 in
/-- Moving rows down keeps the 16 line sums (4 cases). -/
theorem pan_shift_row (a : Fin 4) (s : Sq) (h : Pan s) : Pan (shift (a, 0) s) := by
  obtain ⟨r0, r1, r2, r3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3⟩ := h
  fin_cases a <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [shift] <;> omega

set_option maxHeartbeats 4000000 in
/-- Moving columns right keeps the 16 line sums (4 cases). -/
theorem pan_shift_col (b : Fin 4) (s : Sq) (h : Pan s) : Pan (shift (0, b) s) := by
  obtain ⟨r0, r1, r2, r3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3⟩ := h
  fin_cases b <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [shift] <;> omega

theorem shift_split (p : Fin 4 × Fin 4) (s : Sq) : shift p s = shift (p.1, 0) (shift (0, p.2) s) := by
  funext i j
  simp [shift]

theorem pan_shift (p : Fin 4 × Fin 4) (s : Sq) (h : Pan s) : Pan (shift p s) := by
  rw [shift_split]
  exact pan_shift_row _ _ (pan_shift_col _ _ h)

theorem isPerm_shift (p : Fin 4 × Fin 4) (s : Sq) (h : IsPerm s) : IsPerm (shift p s) := by
  refine ⟨fun i j => h.1 _ _, fun i j i' j' e => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 (i + p.1) (j + p.2) (i' + p.1) (j' + p.2) e
  exact ⟨add_right_cancel h1, add_right_cancel h2⟩

/-- Some cell holds 1 (16 distinct numbers between 1 and 16 use them all). -/
theorem exists_one (s : Sq) (h : IsPerm s) : ∃ i j, s i j = 1 := by
  let f : Fin 4 × Fin 4 → ℤ := fun p => s p.1 p.2
  have hinj : Function.Injective f := fun x y e => Prod.ext (h.2 _ _ _ _ e).1 (h.2 _ _ _ _ e).2
  have hsub : Finset.univ.image f ⊆ Finset.Icc (1 : ℤ) 16 := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr (h.1 x.1 x.2)
  have hcard : (Finset.Icc (1 : ℤ) 16).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have h1 : (1 : ℤ) ∈ Finset.univ.image f := by rw [heq]; simp
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h1
  exact ⟨x.1, x.2, hx⟩

/-! ### The 384 squares -/

def squares : List Sq := (List.product pairs N24).map fun x => shift (-x.1.1, -x.1.2) (sqOf x.2)

theorem squares_length : squares.length = 384 := by decide +kernel

theorem squares_nodup : squares.Nodup := by
  apply List.Nodup.of_map cells
  decide +kernel

theorem mem_range16 (x : ℤ) (h1 : 1 ≤ x) (h2 : x ≤ 16) : ∃ k ∈ List.range 16, (k : ℤ) + 1 = x :=
  ⟨(x - 1).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem squares_sound (s : Sq) (hs : s ∈ squares) : Pan s ∧ IsPerm s := by
  obtain ⟨⟨p, t⟩, ht, rfl⟩ := List.mem_map.mp hs
  have htN : t ∈ N24 := (List.mem_product.mp ht).2
  rw [← good1_eq] at htN
  have hc := (check_iff t).mp (List.mem_filter.mp htN).2
  exact ⟨pan_shift _ _ hc.2, isPerm_shift _ _ hc.1⟩

theorem squares_complete (s : Sq) (hP : Pan s) (hI : IsPerm s) : s ∈ squares := by
  obtain ⟨i0, j0, h1⟩ := exists_one s hI
  set s' := shift (i0, j0) s with hs'
  have hP' : Pan s' := pan_shift _ _ hP
  have hI' : IsPerm s' := isPerm_shift _ _ hI
  have h00 : s' 0 0 = 1 := by simp [hs', shift, h1]
  have b01 := hI'.1 0 1
  have b02 := hI'.1 0 2
  have b03 := hI'.1 0 3
  have b33 := hI'.1 3 3
  have r0 := hP'.1
  obtain ⟨kb, hkb, eb⟩ := mem_range16 (s' 0 1) b01.1 b01.2
  obtain ⟨kc, hkc, ec⟩ := mem_range16 (s' 0 2) b02.1 b02.2
  obtain ⟨ke, hke, ee⟩ := mem_range16 (s' 3 3) b33.1 b33.2
  set t : ℤ × ℤ × ℤ × ℤ := (1, s' 0 1, s' 0 2, s' 3 3) with ht
  have htup : t ∈ tuples1 := by
    unfold tuples1
    refine List.mem_filter.mpr ⟨?_, by simp only [ht, decide_eq_true_eq]; omega⟩
    refine List.mem_flatMap.mpr ⟨kb, hkb, List.mem_flatMap.mpr ⟨kc, hkc,
      List.mem_map.mpr ⟨ke, hke, ?_⟩⟩⟩
    rw [ht, eb, ec, ee]
  have hsq : sqOf t = s' := by
    rw [determined s' hP', h00]
    rfl
  have hgood : t ∈ N24 := by
    rw [← good1_eq]
    exact List.mem_filter.mpr ⟨htup, (check_iff t).mpr (by rw [hsq]; exact ⟨hI', hP'⟩)⟩
  refine List.mem_map.mpr ⟨((i0, j0), t), List.mem_product.mpr ⟨mem_pairs _, hgood⟩, ?_⟩
  show shift (-(i0, j0).1, -(i0, j0).2) (sqOf t) = s
  rw [hsq, hs', shift_shift]

/-- Narayana's count: exactly 384 pandiagonal magic squares of order 4 with entries 1..16. -/
theorem count_384 : ∃ L : List Sq, L.Nodup ∧ L.length = 384 ∧
    ∀ s : Sq, (Pan s ∧ IsPerm s) ↔ s ∈ L :=
  ⟨squares, squares_nodup, squares_length,
    fun s => ⟨fun h => squares_complete s h.1 h.2, squares_sound s⟩⟩

end GanitaPramana.Pandiagonal384

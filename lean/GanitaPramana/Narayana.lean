/-
Module 4: Narayana Pandita's magic squares (Ganitakaumudi 1356, ch. 14)
Author: codebydaksh

The folding method (samputa-vidhi) for samagarbha orders n = 4k, as reconstructed by
Sridharan and Srinivas (IJHS 2012): add the chadya (made from 1..n) to the chadaka (made from
0, n, 2n, ..., (n-1)n). We check by computation in the kernel that the result is a
pandiagonal magic square for n = 4, 8, 12, and that n = 8 gives the published square N1.
The general theorem (all n = 4k) is the next target, not claimed here.
Core Lean 4 only.
-/

namespace GanitaPramana.Narayana

def cell (sq : List (List Nat)) (i j : Nat) : Nat := (sq.getD i []).getD j 0

def sumOf (l : List Nat) : Nat := l.foldl (· + ·) 0

/-- Rows, columns, and all 2n broken diagonals sum to n(n^2+1)/2, and the entries are 1..n^2. -/
def isPanMagic (n : Nat) (sq : List (List Nat)) : Bool :=
  let M := n * (n * n + 1) / 2
  let idx := List.range n
  let flat := sq.foldr (· ++ ·) []
  sq.length == n &&
  sq.all (fun r => r.length == n && sumOf r == M) &&
  idx.all (fun j => sumOf (idx.map (fun i => cell sq i j)) == M) &&
  idx.all (fun k => sumOf (idx.map (fun i => cell sq i ((i + k) % n))) == M) &&
  idx.all (fun k => sumOf (idx.map (fun i => cell sq i ((k + n * n - i) % n))) == M) &&
  flat.length == n * n &&
  (List.range' 1 (n * n)).all (fun v => flat.contains v)

def chadya (n : Nat) : List (List Nat) :=
  let h := n / 2
  (List.range n).map fun r =>
    let top := decide (r < h)
    let c := if top then h - 1 - r else h - 1 - (r - h)
    (List.range n).map fun j =>
      if (decide (j % 2 = 0)) == top then c + 1 else n - c

def chadaka (n : Nat) : List (List Nat) :=
  let h := n / 2
  let gt := (List.range h).map (fun i => n * i)
  let gb := (List.range h).map (fun i => n * (n - 1 - i))
  (List.range n).map fun r => if r % 2 = 0 then gb ++ gt else gt ++ gb

def folding (n : Nat) : List (List Nat) :=
  List.zipWith (List.zipWith (· + ·)) (chadya n) (chadaka n)

theorem folding_4 : isPanMagic 4 (folding 4) = true := by decide
theorem folding_8 : isPanMagic 8 (folding 8) = true := by decide
set_option maxRecDepth 8192 in
theorem folding_12 : isPanMagic 12 (folding 12) = true := by decide

/-- The 8x8 square N1 as printed in "Namaste Franklin" (arXiv:2108.08915), with the printed 5 at
row 3, column 6 corrected to 15. -/
def N1 : List (List Nat) :=
  [[60, 53, 44, 37, 4, 13, 20, 29],
   [3, 14, 19, 30, 59, 54, 43, 38],
   [58, 55, 42, 39, 2, 15, 18, 31],
   [1, 16, 17, 32, 57, 56, 41, 40],
   [61, 52, 45, 36, 5, 12, 21, 28],
   [6, 11, 22, 27, 62, 51, 46, 35],
   [63, 50, 47, 34, 7, 10, 23, 26],
   [8, 9, 24, 25, 64, 49, 48, 33]]

theorem folding_8_eq_N1 : folding 8 = N1 := by decide

/-- A worked 4x4 knight's-move (turagagati) square: the engine's output with 1 in the top-left cell
and the first choice at each step (site/engine/narayana.js, turagagati([0,0],0,0,0)). -/
def T4 : List (List Nat) := [[1, 14, 4, 15], [8, 11, 5, 10], [13, 2, 16, 3], [12, 7, 9, 6]]

theorem turagagati_example : isPanMagic 4 T4 = true := by decide

/-! ## The cow problem (Ganitakaumudi 13.22, example 16)
"Every year a cow bears a calf; the calf bears from its third year. In twenty years, how many?"
Rule 13.22: subtract the calf's years from the years repeatedly; the remainders are the terms of the
1-fold, 2-fold, ... repeated sums; add those sums, the years and one. -/

/-- Binomial coefficient by the exact multiplicative formula (each step divides exactly). -/
def binom (n k : Nat) : Nat := (List.range k).foldl (fun c i => c * (n - i) / (i + 1)) 1

/-- The k-fold repeated sum (vara-sankalita) of 1..p is C(p+k, k+1). -/
def cowsRule (years t : Nat) : Nat :=
  1 + years + ((List.range years).map (fun j =>
    let k := j + 1
    if t * k < years then binom (years - t * k + k) (k + 1) else 0)).foldl (· + ·) 0

/-- The herd by the recurrence a(n) = a(n-1) + a(n-3), computed in linear time. -/
def herdT : Nat → Nat × Nat × Nat
  | 0 => (1, 2, 3)
  | n + 1 => let (a, b, c) := herdT n; (b, c, c + a)

def herd (n : Nat) : Nat := (herdT n).1

/-- Narayana's answer for twenty years. -/
theorem cows_20 : cowsRule 20 3 = 2745 := by decide

/-- His verbal rule agrees with the recurrence for every year count below 40. -/
theorem cowsRule_eq_herd : ∀ n, n < 40 → cowsRule n 3 = herd n := by decide

end GanitaPramana.Narayana

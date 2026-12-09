/-
Module 2: Brahmagupta's rules for positives, negatives and zero
Brahmasphutasiddhanta (628 CE) 18.30-35. Edition: Sudhakara Dvivedi, Benares 1902.
Author: codebydaksh

Brahmagupta states his arithmetic as a table of cases on dhana (positive), rna (negative)
and kha / sunya (zero). We encode exactly those cases and prove:
  * his case rules for +, -, x are ordinary integer arithmetic (for all integers);
  * his sign rule for division is the same as for multiplication;
  * his 0 / 0 = 0 agrees with Lean's convention, but for a / 0 with a non-zero
    Lean gives 0 while Brahmagupta keeps a fraction with zero divisor (taccheda).
Core Lean 4 only.
-/

namespace GanitaPramana.Brahmagupta

inductive Sgn where
  | dhana | rna | kha
  deriving DecidableEq, Repr

/-- A quantity: its kind and its magnitude (the magnitude of kha is irrelevant). -/
structure Q where
  s : Sgn
  m : Nat
  deriving DecidableEq, Repr

def Q.toInt (x : Q) : Int :=
  match x.s with
  | .dhana => (x.m : Int)
  | .rna => -(x.m : Int)
  | .kha => 0

/-- "their difference", with the sign of the larger (18.30). -/
def diff (p n : Nat) : Q :=
  if p = n then ⟨.kha, 0⟩ else if n < p then ⟨.dhana, p - n⟩ else ⟨.rna, n - p⟩

theorem diff_toInt (p n : Nat) : (diff p n).toInt = (p : Int) - (n : Int) := by
  unfold diff
  split
  · simp [Q.toInt] <;> omega
  · split
    · simp [Q.toInt] <;> omega
    · simp [Q.toInt] <;> omega

/-- 18.30, addition. -/
def add (x y : Q) : Q :=
  match x.s, y.s with
  | .kha, .kha => ⟨.kha, 0⟩
  | .dhana, .kha => x
  | .rna, .kha => x
  | .kha, .dhana => y
  | .kha, .rna => y
  | .dhana, .dhana => ⟨.dhana, x.m + y.m⟩
  | .rna, .rna => ⟨.rna, x.m + y.m⟩
  | .dhana, .rna => diff x.m y.m
  | .rna, .dhana => diff y.m x.m

/-- 18.31-32, subtraction. -/
def sub (x y : Q) : Q :=
  match x.s, y.s with
  | .kha, .kha => ⟨.kha, 0⟩
  | .dhana, .kha => x
  | .rna, .kha => x
  | .kha, .dhana => ⟨.rna, y.m⟩
  | .kha, .rna => ⟨.dhana, y.m⟩
  | .dhana, .rna => ⟨.dhana, x.m + y.m⟩
  | .rna, .dhana => ⟨.rna, x.m + y.m⟩
  | .dhana, .dhana => diff x.m y.m
  | .rna, .rna => diff y.m x.m

/-- 18.33, multiplication. -/
def mul (x y : Q) : Q :=
  match x.s, y.s with
  | .dhana, .dhana => ⟨.dhana, x.m * y.m⟩
  | .rna, .rna => ⟨.dhana, x.m * y.m⟩
  | .dhana, .rna => ⟨.rna, x.m * y.m⟩
  | .rna, .dhana => ⟨.rna, x.m * y.m⟩
  | _, _ => ⟨.kha, 0⟩

theorem add_is_int_add (x y : Q) : (add x y).toInt = x.toInt + y.toInt := by
  obtain ⟨s1, a⟩ := x
  obtain ⟨s2, b⟩ := y
  cases s1 <;> cases s2 <;> simp only [add] <;> (try rw [diff_toInt]) <;> simp [Q.toInt] <;> omega

theorem sub_is_int_sub (x y : Q) : (sub x y).toInt = x.toInt - y.toInt := by
  obtain ⟨s1, a⟩ := x
  obtain ⟨s2, b⟩ := y
  cases s1 <;> cases s2 <;> simp only [sub] <;> (try rw [diff_toInt]) <;> simp [Q.toInt] <;> omega

theorem mul_is_int_mul (x y : Q) : (mul x y).toInt = x.toInt * y.toInt := by
  obtain ⟨s1, a⟩ := x
  obtain ⟨s2, b⟩ := y
  cases s1 <;> cases s2 <;> simp [mul, Q.toInt, Int.mul_neg, Int.neg_mul]

/-! ## Division, 18.34-35 -/

/-- Result of a division in Brahmagupta's scheme: a sign, or "taccheda" (divisor zero). -/
inductive DivSign where
  | sign (s : Sgn)
  | taccheda
  deriving DecidableEq, Repr

def mulSgn : Sgn → Sgn → Sgn
  | .kha, _ => .kha
  | _, .kha => .kha
  | .dhana, .dhana => .dhana
  | .rna, .rna => .dhana
  | .dhana, .rna => .rna
  | .rna, .dhana => .rna

/-- 18.34 (sign rules and 0/0 = 0) and 18.35 (non-zero / 0 keeps zero as divisor;
0 / non-zero is a fraction whose value is zero). -/
def divSgn : Sgn → Sgn → DivSign
  | .dhana, .dhana => .sign .dhana
  | .rna, .rna => .sign .dhana
  | .dhana, .rna => .sign .rna
  | .rna, .dhana => .sign .rna
  | .kha, .kha => .sign .kha
  | .kha, _ => .sign .kha
  | _, .kha => .taccheda

/-- For non-zero quantities the sign rule of division is the sign rule of multiplication,
which is what makes it consistent with a / b = a * (1 / b). -/
theorem div_sign_eq_mul_sign (s t : Sgn) (hs : s ≠ .kha) (ht : t ≠ .kha) :
    divSgn s t = .sign (mulSgn s t) := by
  cases s <;> cases t <;> simp_all [divSgn, mulSgn]

theorem mul_sign_agrees (x y : Q) (hx : x.s ≠ .kha) (hy : y.s ≠ .kha) :
    (mul x y).s = mulSgn x.s y.s := by
  obtain ⟨s1, a⟩ := x
  obtain ⟨s2, b⟩ := y
  cases s1 <;> cases s2 <;> simp_all [mul, mulSgn]

/-- "khabhaktaṃ kham": zero divided by zero is zero (18.34). -/
theorem zero_div_zero : divSgn .kha .kha = .sign .kha := rfl

/-- Lean's own convention gives the same answer for 0 / 0. -/
theorem lean_zero_div_zero : (0 : Int) / 0 = 0 := by decide

/-- But for a non-zero divided by zero they part ways: Brahmagupta keeps a taccheda,
Lean's convention returns 0. -/
theorem nonzero_div_zero_differs : divSgn .dhana .kha = .taccheda ∧ (5 : Int) / 0 = 0 := by
  decide

/-- 18.35: the square of a negative is positive, of zero is zero. -/
theorem square_of_negative (m : Nat) : (mul ⟨.rna, m⟩ ⟨.rna, m⟩).s = .dhana := rfl
theorem square_of_zero (m : Nat) : (mul ⟨.kha, m⟩ ⟨.kha, m⟩).toInt = 0 := rfl

end GanitaPramana.Brahmagupta

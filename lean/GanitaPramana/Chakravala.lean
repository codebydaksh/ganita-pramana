/-
Module 3: the chakravala method (Jayadeva, Bhaskara II, Bijaganita 1150)
Author: codebydaksh

What is proved here, for every n and every state (no examples needed):
  * `bhavana`: Brahmagupta's composition identity.
  * `divides_of_coprime`: if a^2 - n b^2 = k, gcd(b, k) = 1 and k | a + b m, then k | m^2 - n and k | a m + n b.
    This is why every chakravala step lands on whole numbers.
  * `step_invariant`: one chakravala step keeps a^2 - n b^2 = k.
  * `run_invariant`: so does any number of steps; hence `correct_when_k_one`: if the method stops at
    k = 1, it has produced a solution of a^2 - n b^2 = 1.
Universal halting is established in ChakravalaProgramAll, nontriviality in ChakravalaNontrivial,
minimality and fundamentality in PellMin and PellFundamental, and arbitrary-run fundamentality in
ChakravalaRuns. The worked examples at the end are checked by computation.
Uses Mathlib.
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GanitaPramana.Chakravala

/-- Brahmagupta's bhavana: composing two triples (a, b, k) and (c, d, l). -/
theorem bhavana (n a b c d : ℤ) :
    (a * c + n * b * d) ^ 2 - n * (a * d + b * c) ^ 2 = (a ^ 2 - n * b ^ 2) * (c ^ 2 - n * d ^ 2) := by
  ring

/-- The key identity behind a step: compose (a, b, k) with (m, 1, m^2 - n). -/
theorem step_identity (n a b m : ℤ) :
    (a * m + n * b) ^ 2 - n * (a + b * m) ^ 2 = (a ^ 2 - n * b ^ 2) * (m ^ 2 - n) := by
  ring

/-- Divisibility: if k | a + b m and b is prime to k, then k | m^2 - n and k | a m + n b. -/
theorem divides_of_coprime (n a b m k : ℤ) (hk : a ^ 2 - n * b ^ 2 = k)
    (hcop : IsCoprime b k) (hdiv : k ∣ a + b * m) :
    k ∣ m ^ 2 - n ∧ k ∣ a * m + n * b := by
  -- b^2 (m^2 - n) = (a + b m)(b m - a) + k
  have key : b ^ 2 * (m ^ 2 - n) = (a + b * m) * (b * m - a) + k := by rw [← hk]; ring
  have h1 : k ∣ b ^ 2 * (m ^ 2 - n) := by
    rw [key]; exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_refl k)
  have hcop2 : IsCoprime (b ^ 2) k := hcop.pow_left
  have h2 : k ∣ m ^ 2 - n := hcop2.symm.dvd_of_dvd_mul_left h1
  refine ⟨h2, ?_⟩
  -- a m + n b = m (a + b m) - b (m^2 - n)
  have e : a * m + n * b = m * (a + b * m) - b * (m ^ 2 - n) := by ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_right h2 _)

/-- A chakravala state: a^2 - n b^2 = k. -/
structure State where
  a : ℤ
  b : ℤ
  k : ℤ
deriving DecidableEq, Repr

def Valid (n : ℤ) (s : State) : Prop := s.a ^ 2 - n * s.b ^ 2 = s.k

/-- One step with a chosen m (the choice rule is separate): divide the composed triple by k. -/
def step (n m : ℤ) (s : State) : State :=
  ⟨(s.a * m + n * s.b) / s.k, (s.a + s.b * m) / s.k, (m ^ 2 - n) / s.k⟩

/-- One step keeps the equation, whenever the three divisions are exact. -/
theorem step_invariant (n m : ℤ) (s : State) (hv : Valid n s) (hk : s.k ≠ 0)
    (h1 : s.k ∣ s.a * m + n * s.b) (h2 : s.k ∣ s.a + s.b * m) (h3 : s.k ∣ m ^ 2 - n) :
    Valid n (step n m s) := by
  simp only [Valid, step]
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  obtain ⟨z, hz⟩ := h3
  rw [hx, hy, hz, Int.mul_ediv_cancel_left _ hk, Int.mul_ediv_cancel_left _ hk,
    Int.mul_ediv_cancel_left _ hk]
  have hid := step_identity n s.a s.b m
  unfold Valid at hv
  rw [hx, hy, hz, hv] at hid
  -- hid : (k x)^2 - n (k y)^2 = k (k z), so k^2 (x^2 - n y^2) = k^2 z
  have hk2 : s.k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have : s.k ^ 2 * (x ^ 2 - n * y ^ 2) = s.k ^ 2 * z := by linear_combination hid
  exact mul_left_cancel₀ hk2 this

/-- With b prime to k, the hypothesis k | a + b m is enough for the whole step. -/
theorem step_invariant' (n m : ℤ) (s : State) (hv : Valid n s) (hk : s.k ≠ 0)
    (hcop : IsCoprime s.b s.k) (h2 : s.k ∣ s.a + s.b * m) : Valid n (step n m s) := by
  obtain ⟨h3, h1⟩ := divides_of_coprime n s.a s.b m s.k hv hcop h2
  exact step_invariant n m s hv hk h1 h2 h3

/-- A run: a list of choices of m, each step meeting the exactness conditions. -/
inductive Run (n : ℤ) : State → State → Prop
  | done (s : State) : Run n s s
  | next (s t : State) (m : ℤ) (hk : s.k ≠ 0) (h1 : s.k ∣ s.a * m + n * s.b)
      (h2 : s.k ∣ s.a + s.b * m) (h3 : s.k ∣ m ^ 2 - n) (rest : Run n (step n m s) t) : Run n s t

theorem run_invariant (n : ℤ) {s t : State} (r : Run n s t) (hv : Valid n s) : Valid n t := by
  induction r with
  | done s => exact hv
  | next s t m hk h1 h2 h3 rest ih => exact ih (step_invariant n m s hv hk h1 h2 h3)

/-- Correctness: if a run from a valid start ends with k = 1, its (a, b) solves Pell's equation. -/
theorem correct_when_k_one (n : ℤ) {s t : State} (r : Run n s t) (hv : Valid n s) (h : t.k = 1) :
    t.a ^ 2 - n * t.b ^ 2 = 1 := by
  have := run_invariant n r hv
  unfold Valid at this
  rw [this, h]

/-- Every start (a, 1, a^2 - n) is valid. -/
theorem start_valid (n a : ℤ) : Valid n ⟨a, 1, a ^ 2 - n⟩ := by
  unfold Valid; ring

/-! ### Bhaskara's rule and worked examples (checked by computation)

`choose` picks m > 0 with k | a + b m and |m^2 - n| least (ties: the smaller m), searching a window around
sqrt n that always contains the best candidate. `chakravala` iterates until k = 1, with fuel. -/

def isqrt (n : ℕ) : ℕ := Nat.sqrt n

def choose (n : ℤ) (s : State) : ℤ :=
  let K := s.k.natAbs
  let r := (isqrt n.toNat : ℤ)
  let cands := (List.range (4 * K + 6)).map (fun i => r - 2 * K - 2 + i)
  let ok := cands.filter (fun m => 0 < m ∧ (s.a + s.b * m) % (K : ℤ) = 0)
  ok.foldl (fun best m => if (m ^ 2 - n).natAbs < (best ^ 2 - n).natAbs then m else best)
    (ok.headD 1)

def chakravala (n : ℤ) : ℕ → State → State
  | 0, s => s
  | fuel + 1, s =>
    if s.k = 1 then s
    else
      let m := choose n s
      let t := step n m s
      chakravala n fuel ⟨t.a.natAbs, t.b.natAbs, t.k⟩

def startState (n : ℤ) : State :=
  let r := (isqrt n.toNat : ℤ)
  let a := if n - r ^ 2 ≤ (r + 1) ^ 2 - n then r else r + 1
  ⟨a, 1, a ^ 2 - n⟩

/-- Bhaskara's example, Bijaganita: 61 x^2 + 1 = y^2, least solution x = 226153980, y = 1766319049. -/
theorem bhaskara_61 : chakravala 61 50 (startState 61) = ⟨1766319049, 226153980, 1⟩ := by decide +kernel

/-- Bhaskara's other example: 67 x^2 + 1 = y^2, x = 5967, y = 48842. -/
theorem bhaskara_67 : chakravala 67 50 (startState 67) = ⟨48842, 5967, 1⟩ := by decide +kernel

theorem check_61 : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by norm_num
theorem check_67 : (48842 : ℤ) ^ 2 - 67 * 5967 ^ 2 = 1 := by norm_num

end GanitaPramana.Chakravala

/-
Module 3, termination, part 4: the computable `choose` in Chakravala.lean returns a best m.
Author: codebydaksh

`choose n s` scans the window r - 2K - 2, ..., r + 2K + 3 (r = isqrt n, K = |k|), keeps the m > 0 with
k | a + b m, and returns the one with the least |m^2 - n| (the first such, so ties go to the smaller m).
Proved here:
  * `pick_spec`: the scan returns an element of the list that is least for |m^2 - n|.
  * `cover`: for every allowed x > 0 there is an allowed y in the window with |y^2 - n| <= |x^2 - n|
    (one of the two allowed numbers nearest sqrt n, on either side). No condition on K is needed.
  * `choose_best`: so, for every state with k nonzero and b prime to k, `choose n s` is a best m
    in the sense of `BestIn` (part 3). Hence part 3's halting theorem applies to `choose`.
Added 2026-12-07; subsequently compiled successfully.
-/
import GanitaPramana.ChakravalaLink

namespace GanitaPramana.ChakravalaChoose
open GanitaPramana.Chakravala GanitaPramana.ChakravalaLink

/-- Keep the first element with the least value of f. -/
def pick (f : ℤ → ℕ) (init : ℤ) (L : List ℤ) : ℤ :=
  L.foldl (fun best m => if f m < f best then m else best) init

theorem pick_spec (f : ℤ → ℕ) : ∀ (L : List ℤ) (init : ℤ),
    (pick f init L = init ∨ pick f init L ∈ L) ∧ f (pick f init L) ≤ f init ∧
      ∀ y ∈ L, f (pick f init L) ≤ f y
  | [], init => by simp [pick]
  | x :: L, init => by
    by_cases hx : f x < f init
    · have hp : pick f init (x :: L) = pick f x L := by simp [pick, hx]
      obtain ⟨h1, h2, h3⟩ := pick_spec f L x
      rw [hp]
      refine ⟨?_, by omega, ?_⟩
      · rcases h1 with h | h
        · exact Or.inr (by simp [h])
        · exact Or.inr (by simp [h])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h2
        · exact h3 y hy
    · have hp : pick f init (x :: L) = pick f init L := by simp [pick, hx]
      obtain ⟨h1, h2, h3⟩ := pick_spec f L init
      rw [hp]
      refine ⟨?_, h2, ?_⟩
      · rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact h3 y hy

/-- The list of allowed m scanned by `choose`, with K = |k| and R = isqrt n as parameters. -/
def okList (a b : ℤ) (K R : ℕ) : List ℤ :=
  ((List.range (4 * K + 6)).map (fun i => (R : ℤ) - 2 * (K : ℤ) - 2 + (i : ℤ))).filter
    (fun m => 0 < m ∧ (a + b * m) % (K : ℤ) = 0)

theorem choose_eq (n : ℤ) (s : State) :
    choose n s = pick (fun m => (m ^ 2 - n).natAbs)
      ((okList s.a s.b s.k.natAbs (isqrt n.toNat)).headD 1) (okList s.a s.b s.k.natAbs (isqrt n.toNat)) :=
  rfl

theorem of_mem_ok {a b m : ℤ} {K R : ℕ} (h : m ∈ okList a b K R) :
    0 < m ∧ (a + b * m) % (K : ℤ) = 0 := by
  have := (List.mem_filter.mp h).2
  simpa using this

theorem mem_ok_of {a b m : ℤ} {K R : ℕ} (hw1 : (R : ℤ) - 2 * K - 2 ≤ m) (hw2 : m < (R : ℤ) + 2 * K + 4)
    (hm : 0 < m) (hd : (a + b * m) % (K : ℤ) = 0) : m ∈ okList a b K R := by
  let i : ℕ := (m - ((R : ℤ) - 2 * K - 2)).toNat
  have offset : (i : ℤ) = m - ((R : ℤ) - 2 * K - 2) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hw1)
  have hi : i < 4 * K + 6 := by omega
  have value : (R : ℤ) - 2 * K - 2 + (i : ℤ) = m := by omega
  unfold okList
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hm, hd]⟩
  apply List.mem_map.mpr
  refine ⟨(i : ℤ), ?_, value⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_range.mpr hi, by simp⟩

/-- The allowed number just above sqrt n. -/
theorem exists_hi (a b _n x : ℤ) (K R : ℕ) (hK : 0 < K) (hxK : (K : ℤ) ∣ a + b * x) :
    ∃ y ∈ okList a b K R, (R : ℤ) + 1 ≤ y ∧ y ≤ (R : ℤ) + K ∧ ∃ Q : ℤ, y = x - K * Q := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  set q := (x - R - 1) % (K : ℤ) with hq
  have hq0 : 0 ≤ q := Int.emod_nonneg _ hKz.ne'
  have hqK : q < K := Int.emod_lt_of_pos _ hKz
  have hdef := Int.emod_def (x - R - 1) (K : ℤ)
  have hR : (0 : ℤ) ≤ R := by positivity
  refine ⟨R + 1 + q, ?_, by linarith, by linarith, (x - R - 1) / K, by linarith⟩
  apply mem_ok_of (by linarith) (by linarith) (by linarith)
  apply Int.emod_eq_zero_of_dvd
  have e : a + b * (R + 1 + q) = (a + b * x) + (K : ℤ) * (-(b * ((x - R - 1) / K))) := by
    linear_combination b * hdef + b * hq
  rw [e]
  exact dvd_add hxK (dvd_mul_right _ _)

theorem natAbs_le_of_abs_le {z w : ℤ} (h : |z| ≤ |w|) : z.natAbs ≤ w.natAbs := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- Every allowed x > 0 is matched or beaten by an allowed y in the window. -/
theorem cover (a b n x : ℤ) (K R : ℕ) (hK : 0 < K) (hR0 : (0 : ℤ) ≤ R)
    (hR1 : (R : ℤ) ^ 2 ≤ n) (hR2 : n < ((R : ℤ) + 1) ^ 2) (hx : 0 < x) (hxK : (K : ℤ) ∣ a + b * x) :
    ∃ y ∈ okList a b K R, (y ^ 2 - n).natAbs ≤ (x ^ 2 - n).natAbs := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  obtain ⟨y, hy, hy1, hy2, Q, hyQ⟩ := exists_hi a b n x K R hK hxK
  rcases le_or_gt ((R : ℤ) + 1) x with hxR | hxR
  · -- x above sqrt n: y <= x, and both squares exceed n
    have hQ : 0 ≤ Q := by
      by_contra hQ
      push Not at hQ
      have := mul_le_mul_of_nonneg_left (show Q ≤ -1 by omega) hKz.le
      linarith
    have hyx : y ≤ x := by nlinarith [mul_nonneg hKz.le hQ]
    refine ⟨y, hy, natAbs_le_of_abs_le ?_⟩
    have hy0 : (0 : ℤ) ≤ y := by linarith
    have h1 : n < y ^ 2 := by
      nlinarith [mul_le_mul hy1 hy1 (by linarith : (0 : ℤ) ≤ (R : ℤ) + 1) hy0]
    have h2 : y ^ 2 ≤ x ^ 2 := by nlinarith [mul_le_mul hyx hyx hy0 (by linarith : (0 : ℤ) ≤ x)]
    rw [abs_of_pos (show (0 : ℤ) < y ^ 2 - n by linarith),
      abs_of_pos (show (0 : ℤ) < x ^ 2 - n by linarith)]
    linarith
  · -- x below sqrt n: the allowed number just below, y - K, lies between x and sqrt n
    have hQ : Q ≤ -1 := by
      by_contra hQ
      push Not at hQ
      have := mul_nonneg hKz.le (show (0 : ℤ) ≤ Q by omega)
      linarith
    set z := y - K with hz
    have hzx : x ≤ z := by nlinarith [mul_le_mul_of_nonneg_left (show Q + 1 ≤ 0 by omega) hKz.le]
    have hzR : z ≤ R := by linarith
    have hzmem : z ∈ okList a b K R := by
      apply mem_ok_of (by linarith) (by linarith) (by linarith)
      apply Int.emod_eq_zero_of_dvd
      have e : a + b * z = (a + b * x) + (K : ℤ) * (-(b * (Q + 1))) := by
        rw [hz, hyQ]; ring
      rw [e]
      exact dvd_add hxK (dvd_mul_right _ _)
    refine ⟨z, hzmem, natAbs_le_of_abs_le ?_⟩
    have hz0 : (0 : ℤ) ≤ z := by linarith
    have h1 : z ^ 2 ≤ n := by nlinarith [mul_le_mul hzR hzR hz0 hR0]
    have h2 : x ^ 2 ≤ z ^ 2 := by nlinarith [mul_le_mul hzx hzx hx.le hz0]
    rw [abs_of_nonpos (show z ^ 2 - n ≤ 0 by linarith),
      abs_of_nonpos (show x ^ 2 - n ≤ 0 by linarith)]
    linarith

/-- `choose` returns a best m, for every state with k nonzero and b prime to k. -/
theorem choose_best (n : ℤ) (hn : 0 ≤ n) (s : State) (hk : s.k ≠ 0) (hbk : IsCoprime s.b s.k) :
    BestIn n s (choose n s) := by
  rw [choose_eq]
  set K := s.k.natAbs with hKdef
  set R := isqrt n.toNat with hRdef
  have hK : 0 < K := Int.natAbs_pos.mpr hk
  have hR1 : (R : ℤ) ^ 2 ≤ n := by
    have h := Nat.sqrt_le' n.toNat
    have h' : ((R ^ 2 : ℕ) : ℤ) ≤ (n.toNat : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hn] at h'
    exact_mod_cast h'
  have hR2 : n < ((R : ℤ) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' n.toNat
    have h' : (n.toNat : ℤ) < (((R + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hn] at h'
    exact_mod_cast h'
  have hR0 : (0 : ℤ) ≤ R := by positivity
  -- the class of allowed m is not empty
  obtain ⟨u, v, huv⟩ := hbk
  have hm0 : s.k ∣ s.a + s.b * (-s.a * u) := ⟨s.a * v, by linear_combination (-s.a) * huv⟩
  obtain ⟨y0, hy0, _⟩ := exists_hi s.a s.b n (-s.a * u) K R hK (Int.natAbs_dvd.mpr hm0)
  have hne : okList s.a s.b K R ≠ [] := List.ne_nil_of_mem hy0
  obtain ⟨y1, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hinit : (okList s.a s.b K R).headD 1 ∈ okList s.a s.b K R := by rw [hcons]; simp
  have spec := pick_spec (fun m => (m ^ 2 - n).natAbs) (okList s.a s.b K R)
    ((okList s.a s.b K R).headD 1)
  set res := pick (fun m => (m ^ 2 - n).natAbs) ((okList s.a s.b K R).headD 1) (okList s.a s.b K R)
  have hres : res ∈ okList s.a s.b K R := by
    rcases spec.1 with h | h
    · rw [h]; exact hinit
    · exact h
  obtain ⟨hpos, hmod⟩ := of_mem_ok hres
  refine ⟨hpos, Int.natAbs_dvd.mp (Int.dvd_of_emod_eq_zero hmod), ?_⟩
  intro x hx hxk
  obtain ⟨y, hy, hyle⟩ := cover s.a s.b n x K R hK hR0 hR1 hR2 hx (Int.natAbs_dvd.mpr hxk)
  have h : (res ^ 2 - n).natAbs ≤ (x ^ 2 - n).natAbs := le_trans (spec.2.2 y hy) hyle
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast h

end GanitaPramana.ChakravalaChoose

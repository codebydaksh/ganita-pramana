/-
Word-numerals (bhutasankhya) in the astronomy modules, checked in the kernel.
Author: codebydaksh

Each verse number is given as the list of word values in the order the verse says them (units first);
a word worth 10 or more (e.g. rada = 32, tithi = 15) fills two places. `decode` reads them, and each theorem
says that the printed words give the number the code uses. The word lists are transcribed from the page
images (sources/astronomy/ss_verses.yaml and tests/nilakantha.test.mjs carry the same lists and the
Sanskrit; tests/bhutasankhya.test.mjs checks the JavaScript decoder on them).
Core Lean 4 only.
-/
namespace GanitaPramana.Bhutasankhya

/-- Number of decimal digits a word value fills (0 fills one place). -/
def width (v : Nat) : Nat := if v < 10 then 1 else 2

/-- Read word values, units first. -/
def decode (ws : List Nat) : Nat :=
  (ws.foldl (fun (acc : Nat × Nat) v => (acc.1 + v * 10 ^ acc.2, acc.2 + width v)) (0, 0)).1

/-- khacatushka = four zeros -/
def kha4 : List Nat := [0, 0, 0, 0]

-- Surya Siddhanta (Hall and Bapu Deva Sastri, 1859)
theorem ss_1_29_sun : decode (kha4 ++ [32, 4]) = 4320000 := by decide
theorem ss_1_30_moon : decode [6, 3, 3, 3, 5, 7, 7, 5] = 57753336 := by decide
theorem ss_1_30_mars : decode [2, 3, 8, 6, 9, 2, 2] = 2296832 := by decide
theorem ss_1_31_mercury : decode [0, 6, 0, 7, 3, 9, 7, 1] = 17937060 := by decide
theorem ss_1_31_jupiter : decode [0, 2, 2, 4, 6, 3] = 364220 := by decide
theorem ss_1_32_venus : decode [6, 7, 3, 2, 2, 0, 7] = 7022376 := by decide
theorem ss_1_32_saturn : decode [8, 6, 5, 6, 4, 1] = 146568 := by decide
theorem ss_1_33_apogee : decode [3, 0, 2, 8, 8, 4] = 488203 := by decide
theorem ss_1_33_node : decode [8, 3, 2, 2, 3, 2] = 232238 := by decide
theorem ss_1_34_risings : decode [8, 2, 8, 7, 3, 2, 2, 8, 5, 1] = 1582237828 := by decide
theorem ss_1_37_civil : decode [8, 2, 8, 7, 1, 9, 7, 7, 15] = 1577917828 := by decide
theorem ss_1_37_lunar : decode [0, 8, 0, 0, 0, 0, 3, 0, 6, 1] = 1603000080 := by decide
theorem ss_1_47_to_krita : decode (kha4 ++ [2, 7, 3, 5, 9, 1]) = 1953720000 := by decide
/-- The text's own consistency: civil days = asterism risings - solar revolutions. -/
theorem ss_days_consistent : decode [8, 2, 8, 7, 3, 2, 2, 8, 5, 1] - decode (kha4 ++ [32, 4]) =
    decode [8, 2, 8, 7, 1, 9, 7, 7, 15] := by decide
-- the sine table, 2.17-22 (first and last entries; 3178 is the printed 18th sine, see sources)
theorem ss_2_17_first : decode [25, 2] = 225 := by decide
theorem ss_2_20_printed : decode [8, 7, 1, 3] = 3178 := by decide
theorem ss_2_22_last : decode [8, 3, 4, 3] = 3438 := by decide

-- Tantrasangraha (Sarma 1977, pp. 9-10)
theorem ts_1_16_moon : decode [0, 2, 33, 5, 7, 7, 5] = 57753320 := by decide
theorem ts_1_17_mercury : decode [8, 4, 0, 7, 3, 9, 7, 1] = 17937048 := by decide
theorem ts_1_18_venus : decode [8, 6, 2, 2, 2, 0, 7] = 7022268 := by decide
theorem ts_1_18_saturn : decode [12, 6, 6, 14] = 146612 := by decide
theorem ts_1_19_civil : decode [0, 0, 5, 17, 9, 7, 7, 5, 1] = 1577917500 := by decide

end GanitaPramana.Bhutasankhya

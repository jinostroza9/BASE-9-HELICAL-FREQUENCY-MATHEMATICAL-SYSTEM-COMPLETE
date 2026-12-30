import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.InformationTheory

def PHI9_Q : ℚ := 16 / 9

def compressionRatio (origSize compSize : ℚ) : ℚ :=
  origSize / compSize

def redundancy (entropy avgLength : ℚ) : ℚ :=
  avgLength - entropy

theorem zero_redundancy_if_equal (h : ℚ) :
    redundancy h h = 0 := by
  unfold redundancy
  ring

theorem additive_redundancy_in_length (entropy baseL deltaL : ℚ) :
    redundancy entropy (baseL + deltaL) = redundancy entropy baseL + deltaL := by
  unfold redundancy
  ring

theorem identity_compression_ratio (size : ℚ) (hsize : size ≠ 0) :
    compressionRatio size size = 1 := by
  unfold compressionRatio
  field_simp [hsize]

theorem coherent_compression_ratio (compSize r : ℚ) (h : compSize ≠ 0) :
    compressionRatio (r * compSize) compSize = r := by
  unfold compressionRatio
  field_simp [h]

theorem subtractive_redundancy_in_entropy (entropy deltaH avgLength : ℚ) :
    redundancy (entropy + deltaH) avgLength = redundancy entropy avgLength - deltaH := by
  unfold redundancy
  ring

theorem phi9_compression_ratio (compSize : ℚ) (h : compSize ≠ 0) :
    compressionRatio (PHI9_Q * compSize) compSize = PHI9_Q := by
  unfold compressionRatio PHI9_Q
  field_simp [h]

end CanonBase9.InformationTheory

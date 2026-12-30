import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.DoublingTheCube

def PHI9_Q : ℚ := 16 / 9

def doubledSide (L1 : ℚ) : ℚ :=
  L1 * PHI9_Q

def cubeVolume (L : ℚ) : ℚ :=
  L ^ 3

def cubeVolumeFactor (L1 : ℚ) : ℚ :=
  cubeVolume (doubledSide L1) / cubeVolume L1

theorem doubled_volume_identity (L1 : ℚ) :
    cubeVolume (doubledSide L1) = cubeVolume L1 * (PHI9_Q ^ 3) := by
  unfold cubeVolume doubledSide
  ring

theorem volume_factor_is_phi9_cubed (L1 : ℚ) (hL1 : L1 ≠ 0) :
    cubeVolumeFactor L1 = PHI9_Q ^ 3 := by
  unfold cubeVolumeFactor cubeVolume doubledSide PHI9_Q
  have hL13 : L1 ^ 3 ≠ 0 := pow_ne_zero 3 hL1
  field_simp [hL13]

theorem doubling_side_nine :
    doubledSide 9 = 16 ∧ cubeVolume 9 = 729 ∧ cubeVolume (doubledSide 9) = 4096 := by
  unfold doubledSide cubeVolume PHI9_Q
  norm_num

end CanonBase9.DoublingTheCube
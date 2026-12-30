import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Duality

def PHI9_Q : ℚ := 16 / 9
def THETA9_Z : ℤ := 324
def ANGULAR_STEP_Z : ℤ := 36

def latticeSteps (angle : ℤ) : ℤ :=
  angle / ANGULAR_STEP_Z

def exactPlanarRadius (r0 : ℚ) (steps36 : ℤ) : ℚ :=
  r0 * (PHI9_Q ^ steps36)

def exactSphericalRadius (r0 : ℚ) (steps36 steps324 : ℤ) : ℚ :=
  r0 * (PHI9_Q ^ steps36) * (PHI9_Q ^ steps324)

theorem zero_azimuth_invariance (r0 : ℚ) (steps36 : ℤ) :
    exactSphericalRadius r0 steps36 0 = exactPlanarRadius r0 steps36 := by
  unfold exactSphericalRadius exactPlanarRadius
  simp

theorem full_circle_is_nine_steps :
    latticeSteps THETA9_Z = 9 := by
  unfold latticeSteps THETA9_Z ANGULAR_STEP_Z
  norm_num

theorem planar_radius_one_canon_step :
    exactPlanarRadius 1 1 = 16 / 9 := by
  unfold exactPlanarRadius PHI9_Q
  norm_num

theorem planar_radius_zero_step (r0 : ℚ) :
    exactPlanarRadius r0 0 = r0 := by
  unfold exactPlanarRadius
  simp

theorem zero_planar_step_invariance (r0 : ℚ) (steps324 : ℤ) :
    exactSphericalRadius r0 0 steps324 = r0 * (PHI9_Q ^ steps324) := by
  unfold exactSphericalRadius
  simp

theorem spherical_radius_one_step_each :
    exactSphericalRadius 1 1 1 = 256 / 81 := by
  unfold exactSphericalRadius PHI9_Q
  norm_num

end CanonBase9.Duality

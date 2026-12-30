import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.AngleTrisection

def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

def trisectAngle (angle : ℚ) : ℚ :=
  angle / 3

theorem reconstruct_angle (angle : ℚ) :
    3 * trisectAngle angle = angle := by
  unfold trisectAngle
  ring

theorem trisection_324 :
    trisectAngle THETA9_Q = 108 := by
  unfold trisectAngle THETA9_Q
  norm_num

theorem trisection_90 :
    trisectAngle 90 = 30 := by
  unfold trisectAngle
  norm_num

theorem trisection_36 :
    trisectAngle U9_Q = 12 := by
  unfold trisectAngle U9_Q
  norm_num

end CanonBase9.AngleTrisection

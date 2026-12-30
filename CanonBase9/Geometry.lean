import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Geometry

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def T9_Q : ℚ := 1 / 3
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

def logarithmicSpiralStep (r0 : ℚ) (k : ℤ) : ℚ :=
  r0 * (PHI9_Q ^ k)

def helicalDistanceSquared (r1 theta1 z1 r2 theta2 z2 : ℚ) : ℚ :=
  (r2 - r1) ^ 2 + (r2 * theta2 - r1 * theta1) ^ 2 + (z2 - z1) ^ 2

def circleSquaring (diameter : ℚ) : ℚ :=
  diameter * 8 / 9

def angleTrisection (L1 : ℚ) : ℚ :=
  L1 * T9_Q

def cubeDuplication (L1 : ℚ) : ℚ :=
  L1 * PHI9_Q

def helicalPythagorasSquared (a9 b9 : ℚ) (k : ℤ) : ℚ :=
  a9 ^ 2 + (b9 ^ 2) * (PHI9_Q ^ (2 * k))

def triangleAngleSum (closed : Bool) (k : ℤ) : ℚ :=
  (if closed then THETA9_Q else THETA9_Q / 2) * (PHI9_Q ^ k)

def helicalCircleArea (diameter : ℚ) : ℚ :=
  PI9_Q * ((diameter / 2) ^ 2)

theorem squaring_diameter_nine :
    circleSquaring 9 = 8 := by
  unfold circleSquaring
  norm_num

theorem trisection_by_three (L1 : ℚ) :
    angleTrisection (3 * L1) = L1 := by
  unfold angleTrisection T9_Q
  ring

theorem cube_duplication_unit :
    cubeDuplication 1 = 16 / 9 := by
  unfold cubeDuplication PHI9_Q
  norm_num

theorem spiral_step_zero (r0 : ℚ) :
    logarithmicSpiralStep r0 (0 : ℤ) = r0 := by
  unfold logarithmicSpiralStep
  simp

theorem closed_triangle_k_zero :
    triangleAngleSum true (0 : ℤ) = 324 := by
  unfold triangleAngleSum THETA9_Q PHI9_Q
  norm_num

theorem half_spiral_triangle_k_zero :
    triangleAngleSum false (0 : ℤ) = 162 := by
  simp only [triangleAngleSum, THETA9_Q, PHI9_Q, Bool.false_eq_true, ↓reduceIte, zpow_zero,
    mul_one]
  norm_num

theorem circle_area_diameter_nine :
    helicalCircleArea 9 = 64 := by
  unfold helicalCircleArea PI9_Q
  norm_num

theorem helical_distance_squared_nonneg (r1 theta1 z1 r2 theta2 z2 : ℚ) :
    0 ≤ helicalDistanceSquared r1 theta1 z1 r2 theta2 z2 := by
  unfold helicalDistanceSquared
  positivity

end CanonBase9.Geometry
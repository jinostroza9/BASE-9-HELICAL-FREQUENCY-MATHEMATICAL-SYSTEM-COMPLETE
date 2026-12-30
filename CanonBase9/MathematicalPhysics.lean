import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MathematicalPhysics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def CS9_Q : ℚ := 342

def squaredDistance2D (x1 y1 x2 y2 : ℚ) : ℚ :=
  (x1 - x2) ^ 2 + (y1 - y2) ^ 2

def lagrangeAngularStep : ℚ :=
  108

def keplerFccDensitySquared (k : ℤ) : ℚ :=
  ((PI9_Q ^ 2) / 18) * (PHI9_Q ^ k)

def problemFrequency (baseFactor : ℚ) (k : ℤ) : ℚ :=
  F0_Q * baseFactor * (PHI9_Q ^ k)

theorem squared_distance_symmetric (x1 y1 x2 y2 : ℚ) :
    squaredDistance2D x1 y1 x2 y2 = squaredDistance2D x2 y2 x1 y1 := by
  unfold squaredDistance2D
  ring

theorem lagrange_three_steps_is_circle :
    3 * lagrangeAngularStep = THETA9_Q := by
  unfold lagrangeAngularStep THETA9_Q
  norm_num

theorem kepler_fcc_density_squared_k_zero :
    keplerFccDensitySquared 0 = 65536 / 118098 := by
  unfold keplerFccDensitySquared PI9_Q
  norm_num

theorem problem_frequency_k_zero (baseFactor : ℚ) :
    problemFrequency baseFactor 0 = F0_Q * baseFactor := by
  unfold problemFrequency
  simp

end CanonBase9.MathematicalPhysics

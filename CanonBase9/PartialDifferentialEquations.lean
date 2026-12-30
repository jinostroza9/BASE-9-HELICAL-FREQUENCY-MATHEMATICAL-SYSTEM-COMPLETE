import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.PartialDifferentialEquations

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def helicalFactor (m : ℤ) : ℚ :=
  PHI9_Q ^ m

def diffusionRatio (alpha dt dx : ℚ) : ℚ :=
  alpha * dt / (dx ^ 2)

def heatPointStep (u_left u_curr u_right r factor : ℚ) : ℚ :=
  u_curr + r * (u_right - 2 * u_curr + u_left) * factor

def laplacePointAverage (u_up u_down u_right u_left : ℚ) : ℚ :=
  (1 / 4 : ℚ) * (u_up + u_down + u_right + u_left)

theorem helical_factor_zero :
    helicalFactor 0 = 1 := by
  unfold helicalFactor
  simp

theorem helical_factor_one :
    helicalFactor 1 = 16 / 9 := by
  unfold helicalFactor PHI9_Q
  norm_num

theorem laplace_uniform_average :
    laplacePointAverage 4 4 4 4 = 4 := by
  unfold laplacePointAverage
  norm_num

theorem heat_steady_step :
    heatPointStep 3 3 3 (1 / 2) (16 / 9) = 3 := by
  unfold heatPointStep
  norm_num

end CanonBase9.PartialDifferentialEquations
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.DifferentialEquations

def PHI9_Q : ℚ := 16 / 9
def E9_Q : ℚ := 9
def STEP_9_Z : ℤ := 36
def THETA9_Z : ℤ := 324

def radialFactor (k : ℤ) : ℚ :=
  PHI9_Q ^ k

def angularFactor (m : ℤ) : ℚ :=
  PHI9_Q ^ m

def eulerStep (y dy factor : ℚ) (h : ℚ := 36) : ℚ :=
  y + h * dy * factor

def basicSolution (y0 : ℚ) (exponent9 : ℤ) : ℚ :=
  y0 * (E9_Q ^ exponent9)

theorem radial_factor_zero :
    radialFactor 0 = 1 := by
  unfold radialFactor
  simp

theorem radial_factor_one :
    radialFactor 1 = 16 / 9 := by
  unfold radialFactor PHI9_Q
  norm_num

theorem angular_factor_two :
    angularFactor 2 = 256 / 81 := by
  unfold angularFactor PHI9_Q
  norm_num

theorem euler_step_canon_example :
    eulerStep 1 1 (radialFactor 1) 1 = 25 / 9 := by
  unfold eulerStep radialFactor PHI9_Q
  norm_num

theorem basic_solution_one_step_nine :
    basicSolution 2 1 = 18 := by
  unfold basicSolution E9_Q
  norm_num

end CanonBase9.DifferentialEquations
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.FluidDynamics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def CS9_Q : ℚ := 342

def reynoldsNumber (rho v L mu : ℚ) : ℚ :=
  rho * v * L / mu

def machNumber (v : ℚ) (c : ℚ := CS9_Q) : ℚ :=
  v / c

def flowRate (Q A : ℚ) : ℚ :=
  Q / A

def continuityEquation (A1 v1 A2 : ℚ) : ℚ :=
  A1 * v1 / A2

def terminalVelocity (r rhoP rhoF mu g : ℚ) : ℚ :=
  2 * (r ^ 2) * (rhoP - rhoF) * g / (9 * mu)

def uniformPotentialFlow (UInf x y : ℚ) : ℚ × ℚ :=
  (UInf * x, UInf * y)

theorem mach_at_canon_sound_speed :
    machNumber CS9_Q CS9_Q = 1 := by
  unfold machNumber CS9_Q
  norm_num

theorem exact_continuity_example :
    continuityEquation 4 3 6 = 2 := by
  unfold continuityEquation
  norm_num

theorem uniform_flow_example :
    uniformPotentialFlow 2 3 5 = (6, 10) := by
  unfold uniformPotentialFlow
  ext <;> norm_num

theorem exact_reynolds_example :
    reynoldsNumber 2 3 6 4 = 9 := by
  unfold reynoldsNumber
  norm_num

theorem terminal_velocity_neutral_buoyancy (r rho mu g : ℚ) :
    terminalVelocity r rho rho mu g = 0 := by
  unfold terminalVelocity
  ring

theorem flow_rate_unit_section (Q : ℚ) :
    flowRate Q 1 = Q := by
  unfold flowRate
  norm_num

theorem continuity_equal_section (A v : ℚ) (hA : A ≠ 0) :
    continuityEquation A v A = v := by
  unfold continuityEquation
  field_simp [hA]

end CanonBase9.FluidDynamics
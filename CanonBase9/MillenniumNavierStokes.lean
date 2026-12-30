import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumNavierStokes

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def RHO9_Q : ℚ := 9
def MU9_Q : ℚ := 9
def G9_Q : ℚ := 9
def SOBOLEV_C9_Q : ℚ := 1 / 324

def existenceTimeK (norm_sq : ℚ) (k : Nat) : ℚ :=
  (1 / norm_sq) * (PHI9_Q ^ k)

def dissipationFreqK (mu rho L_sq : ℚ) (k : Nat) : ℚ :=
  (mu / (rho * L_sq)) * (PHI9_Q ^ k)

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem sobolev_constant_inverse_theta9 :
    SOBOLEV_C9_Q = 1 / THETA9_Q := by
  unfold SOBOLEV_C9_Q THETA9_Q
  norm_num

theorem existence_time_k1 (norm_sq : ℚ) :
    existenceTimeK norm_sq 1 = (1 / norm_sq) * (16 / 9) := by
  unfold existenceTimeK PHI9_Q
  ring

theorem navier_frequency_scales :
    ((81 : ℚ) / 2) = 81 / 2 ∧
    ((81 : ℚ) / 2) * 2 = 81 ∧
    ((81 : ℚ) / 2) * 8 = THETA9_Q ∧
    ((81 : ℚ) / 2) * 32 = 1296 := by
  unfold THETA9_Q
  norm_num

theorem reynolds_in_base9_fluids (v L : ℚ) :
    (RHO9_Q * v * L) / MU9_Q = v * L := by
  unfold RHO9_Q MU9_Q
  ring

end CanonBase9.MillenniumNavierStokes
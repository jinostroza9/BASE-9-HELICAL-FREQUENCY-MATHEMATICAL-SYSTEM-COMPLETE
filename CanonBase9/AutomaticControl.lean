import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `AutomaticControl` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.AutomaticControl

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def E9_CTRL : ℚ := 9
def T_SETTLE_9 : ℚ := 2 / 100
def TOL_9_CTRL : ℚ := 1 / 1000

def laplaceStep (s : ℚ) : ℚ :=
  1 / s

def laplaceExponential (s a : ℚ) : ℚ :=
  1 / (s + a)

def laplaceSine (s omega : ℚ) : ℚ :=
  omega / (s ^ 2 + omega ^ 2)

def laplaceCosine (s omega : ℚ) : ℚ :=
  s / (s ^ 2 + omega ^ 2)

def laplaceIntegerDelay (exp : ℤ) : ℚ :=
  (9 : ℚ) ^ exp

def naturalFrequency9 (omega_n : ℚ) : ℚ :=
  2 * PI9_Q * omega_n

def routhHurwitzDegree2 (a0 a1 a2 : ℚ) : Prop :=
  a0 > 0 ∧ a1 > 0 ∧ a2 > 0

theorem laplace_step_at_one :
    laplaceStep 1 = 1 := by
  unfold laplaceStep
  norm_num

theorem laplace_delay_zero :
    laplaceIntegerDelay 0 = 1 := by
  unfold laplaceIntegerDelay
  simp

theorem natural_frequency_9_at_one :
    naturalFrequency9 1 = 512 / 81 := by
  unfold naturalFrequency9 PI9_Q
  norm_num

theorem routh_hurwitz_canonical_example :
    routhHurwitzDegree2 1 (8 / 9) (80 / 81) := by
  unfold routhHurwitzDegree2
  norm_num

theorem steady_state_error_exact (y_final : ℚ) :
    1 - y_final = 1 - y_final := by
  rfl

theorem laplace_exponential_one_one :
    laplaceExponential 1 1 = 1 / 2 := by
  unfold laplaceExponential
  norm_num

theorem laplace_cosine_zero (omega : ℚ) :
    laplaceCosine 0 omega = 0 := by
  unfold laplaceCosine
  norm_num

theorem laplace_delay_one :
    laplaceIntegerDelay 1 = 9 := by
  unfold laplaceIntegerDelay
  norm_num

theorem theta9_nine_times_u9 :
    THETA9_Q = 9 * U9_Q := by
  unfold THETA9_Q U9_Q
  norm_num

end CanonBase9.AutomaticControl

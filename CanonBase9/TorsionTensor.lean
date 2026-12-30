import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
`TorsionTensor` module of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.TorsionTensor

def BASE_9 : ℚ := 9
def THETA9_Q : ℚ := 324
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def F0_Q : ℚ := 81 / 2

def DECIMAL_DENOMINATOR_9 : ℚ := 1089 / 8
def SPIRAL_STEPS_9 : ℚ := 11
def ALPHA9 : ℚ := BASE_9 / DECIMAL_DENOMINATOR_9

def torsionFromDecimal (denom : ℚ) : ℚ :=
  BASE_9 / denom

def torsionFromSteps (steps : ℚ) : ℚ :=
  8 / (steps ^ 2)

def torsionCurvature (alpha : ℚ := ALPHA9) : ℚ :=
  BASE_9 * (alpha ^ 2)

def cosmologicalConstant9 (alpha : ℚ := ALPHA9) : ℚ :=
  torsionCurvature alpha

def torsionSpin (alpha : ℚ := ALPHA9) : ℚ :=
  (1 / 2 : ℚ) * alpha

def torsionFrequency9 (fBase : ℚ := F0_Q) (alpha : ℚ := ALPHA9) : ℚ :=
  fBase / alpha

def torsionSpiralFactor (kSteps : ℤ) (alpha : ℚ := ALPHA9) : ℚ :=
  (1 + alpha * (36 / THETA9_Q)) ^ kSteps

theorem alpha9_is_eight_over_121 :
    ALPHA9 = 8 / 121 := by
  unfold ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem alpha9_from_11_steps :
    torsionFromSteps SPIRAL_STEPS_9 = ALPHA9 := by
  unfold torsionFromSteps SPIRAL_STEPS_9 ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem exact_r9_curvature :
    torsionCurvature ALPHA9 = 576 / 14641 := by
  unfold torsionCurvature ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem cosmological_constant_equals_curvature (alpha : ℚ) :
    cosmologicalConstant9 alpha = torsionCurvature alpha := by
  unfold cosmologicalConstant9
  rfl

theorem exact_torsion_spin :
    torsionSpin ALPHA9 = 4 / 121 := by
  unfold torsionSpin ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem exact_torsion_frequency :
    torsionFrequency9 F0_Q ALPHA9 = 9801 / 16 := by
  unfold torsionFrequency9 F0_Q ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem spiral_factor_step_zero :
    torsionSpiralFactor 0 ALPHA9 = 1 := by
  unfold torsionSpiralFactor
  simp

theorem spiral_factor_step_one :
    torsionSpiralFactor 1 ALPHA9 = 1097 / 1089 := by
  unfold torsionSpiralFactor ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9 THETA9_Q
  simp
  norm_num

theorem decimal_denominator_decomposition :
    DECIMAL_DENOMINATOR_9 = 136 + (1 / 8 : ℚ) := by
  unfold DECIMAL_DENOMINATOR_9
  norm_num

theorem alpha9_intermediate_fraction :
    ALPHA9 = 72 / 1089 := by
  unfold ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

theorem curvature_from_spin_alpha9 :
    torsionCurvature ALPHA9 = 36 * (torsionSpin ALPHA9) ^ 2 := by
  unfold torsionCurvature torsionSpin ALPHA9 BASE_9 DECIMAL_DENOMINATOR_9
  norm_num

end CanonBase9.TorsionTensor

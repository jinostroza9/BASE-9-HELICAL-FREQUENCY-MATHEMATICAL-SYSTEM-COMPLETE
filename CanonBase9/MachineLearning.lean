import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MachineLearning

def LR_9_ML : ℚ := 1 / 100
def N_ITER_9 : Nat := 1000
def SEED_9 : Nat := 42
def E9_ML : ℚ := 9
def PHI9_Q : ℚ := 16 / 9

def predictLinearScalar (x w b : ℚ) : ℚ :=
  x * w + b

def gradientStepScalar (w lr grad : ℚ) : ℚ :=
  w - lr * grad

def integerHelicalFactor (k : ℤ) : ℚ :=
  PHI9_Q ^ k

def exactF1 (precisionVal recallVal : ℚ) : ℚ :=
  2 * precisionVal * recallVal / (precisionVal + recallVal)

theorem prediction_at_zero (w b : ℚ) :
    predictLinearScalar 0 w b = b := by
  unfold predictLinearScalar
  ring

theorem helical_factor_k_zero :
    integerHelicalFactor (0 : ℤ) = 1 := by
  unfold integerHelicalFactor
  simp

theorem zero_gradient_step (w lr : ℚ) :
    gradientStepScalar w lr 0 = w := by
  unfold gradientStepScalar
  ring

theorem f1_identical (p : ℚ) (hp : p ≠ 0) :
    exactF1 p p = p := by
  unfold exactF1
  have h2p : p + p ≠ 0 := by
    intro h0
    exact hp (by linarith)
  field_simp [hp, h2p]
  ring

end CanonBase9.MachineLearning

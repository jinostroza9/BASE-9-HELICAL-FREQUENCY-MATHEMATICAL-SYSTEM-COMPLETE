import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `Optimization` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Canonical constants: LR_9, MAX_ITER_9, TOL_9, MOMENTUM_9, T9_Q, PHI9_Q.
- Scalar gradient step and its cases.
- Momentum step and its cases.
- Ternary midpoint and its properties.
- Thirds and their properties.
- Constant relations and order bounds.
- Everything in `ℚ` and `ℕ`, without floats, without `sqrt`, without real `sin`/`cos`.
-/

namespace CanonBase9.Optimization

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def LR_9 : ℚ := 1 / 10
def MAX_ITER_9 : Nat := 100
def TOL_9 : ℚ := 1 / (10 ^ 8)
def MOMENTUM_9 : ℚ := 9 / 10
def T9_Q : ℚ := 1 / 3
def PHI9_Q : ℚ := 16 / 9

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def scalarGradientStep (x lr g factor : ℚ) : ℚ :=
  x - lr * g * factor

def momentumVelocityStep (v momentum lr g factor : ℚ) : ℚ :=
  momentum * v + lr * g * factor

def ternaryMidpoint (a b : ℚ) : ℚ :=
  (a + b) / 2

def firstThird (a b : ℚ) : ℚ :=
  a + (b - a) * T9_Q

def secondThird (a b : ℚ) : ℚ :=
  b - (b - a) * T9_Q

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem gradient_step_zero_gradient (x lr factor : ℚ) :
    scalarGradientStep x lr 0 factor = x := by
  unfold scalarGradientStep
  ring

theorem midpoint_at_endpoints (a : ℚ) :
    ternaryMidpoint a a = a := by
  unfold ternaryMidpoint
  ring

theorem symmetric_thirds (a b : ℚ) :
    firstThird a b + secondThird a b = a + b := by
  unfold firstThird secondThird T9_Q
  ring

theorem momentum_complement_one :
    MOMENTUM_9 + (1 / 10 : ℚ) = 1 := by
  unfold MOMENTUM_9
  norm_num

-- ============================================================
-- 4. EXTENSIONS: GRADIENT STEP
-- ============================================================

theorem gradient_step_zero_lr (x g factor : ℚ) :
    scalarGradientStep x 0 g factor = x := by
  unfold scalarGradientStep
  ring

theorem gradient_step_zero_factor (x lr g : ℚ) :
    scalarGradientStep x lr g 0 = x := by
  unfold scalarGradientStep
  ring

theorem gradient_step_unit_g (x lr factor : ℚ) :
    scalarGradientStep x lr 1 factor = x - lr * factor := by
  unfold scalarGradientStep
  ring

-- ============================================================
-- 5. EXTENSIONS: MOMENTUM STEP
-- ============================================================

theorem momentum_zero_g (v momentum lr factor : ℚ) :
    momentumVelocityStep v momentum lr 0 factor = momentum * v := by
  unfold momentumVelocityStep
  ring

theorem momentum_zero_lr (v momentum g factor : ℚ) :
    momentumVelocityStep v momentum 0 g factor = momentum * v := by
  unfold momentumVelocityStep
  ring

theorem momentum_zero (v lr g factor : ℚ) :
    momentumVelocityStep v 0 lr g factor = lr * g * factor := by
  unfold momentumVelocityStep
  ring

theorem momentum_one (v lr g factor : ℚ) :
    momentumVelocityStep v 1 lr g factor = v + lr * g * factor := by
  unfold momentumVelocityStep
  ring

theorem momentum_zero_factor (v momentum lr g : ℚ) :
    momentumVelocityStep v momentum lr g 0 = momentum * v := by
  unfold momentumVelocityStep
  ring

-- ============================================================
-- 6. EXTENSIONS: TERNARY MIDPOINT
-- ============================================================

theorem midpoint_zero :
    ternaryMidpoint 0 0 = 0 := by
  unfold ternaryMidpoint
  norm_num

theorem midpoint_symmetric (a b : ℚ) :
    ternaryMidpoint a b = ternaryMidpoint b a := by
  unfold ternaryMidpoint
  ring

theorem midpoint_form (a b : ℚ) :
    ternaryMidpoint a b = a + (b - a) / 2 := by
  unfold ternaryMidpoint
  ring

theorem midpoint_double (a b : ℚ) :
    ternaryMidpoint a b * 2 = a + b := by
  unfold ternaryMidpoint
  ring

-- ============================================================
-- 7. EXTENSIONS: THIRDS
-- ============================================================

theorem first_third_endpoints (a : ℚ) :
    firstThird a a = a := by
  unfold firstThird
  ring

theorem second_third_endpoints (a : ℚ) :
    secondThird a a = a := by
  unfold secondThird
  ring

theorem first_third_form (a b : ℚ) :
    firstThird a b = a + (b - a) / 3 := by
  unfold firstThird T9_Q
  ring

theorem second_third_form (a b : ℚ) :
    secondThird a b = b - (b - a) / 3 := by
  unfold secondThird T9_Q
  ring

theorem first_third_combination (a b : ℚ) :
    firstThird a b = (2 / 3) * a + (1 / 3) * b := by
  unfold firstThird T9_Q
  ring

theorem second_third_combination (a b : ℚ) :
    secondThird a b = (1 / 3) * a + (2 / 3) * b := by
  unfold secondThird T9_Q
  ring

-- ============================================================
-- 8. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem momentum_plus_lr :
    MOMENTUM_9 + LR_9 = 1 := by
  unfold MOMENTUM_9 LR_9
  norm_num

theorem tol_times_ten_to_eight :
    TOL_9 * (10 ^ 8 : ℚ) = 1 := by
  unfold TOL_9
  norm_num

theorem t9_times_three :
    T9_Q * 3 = 1 := by
  unfold T9_Q
  norm_num

theorem phi9_value :
    PHI9_Q = 16 / 9 := by
  unfold PHI9_Q
  norm_num

-- ============================================================
-- 9. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem LR_pos : 0 < LR_9 := by
  unfold LR_9
  norm_num

theorem LR_lt_one : LR_9 < 1 := by
  unfold LR_9
  norm_num

theorem MOMENTUM_pos : 0 < MOMENTUM_9 := by
  unfold MOMENTUM_9
  norm_num

theorem MOMENTUM_lt_one : MOMENTUM_9 < 1 := by
  unfold MOMENTUM_9
  norm_num

theorem TOL_pos : 0 < TOL_9 := by
  unfold TOL_9
  norm_num

theorem T9_pos : 0 < T9_Q := by
  unfold T9_Q
  norm_num

theorem T9_lt_one : T9_Q < 1 := by
  unfold T9_Q
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem PHI9_gt_one : 1 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

end CanonBase9.Optimization
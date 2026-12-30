import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `MLBase9` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Canonical constants: PHI9_Q, PI9_Q, U9_Q, THETA9_Q, STEP_B9.
- Grid node and its properties.
- Rational update and its cases.
- Projected update and its cases.
- Two-step update and closed form.
- Relations with constants and order bounds.
- Everything in ℚ, without floats, without `sqrt`, without real `sin`/`cos`.
-/

namespace CanonBase9.MLBase9

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324
def STEP_B9 : ℚ := 1 / 9

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def gridNode (k step : ℚ) : ℚ :=
  k * step

def rationalUpdate (w grad lr : ℚ) : ℚ :=
  w - lr * grad

def projectedUpdate (k grad lr step : ℚ) : ℚ :=
  rationalUpdate (gridNode k step) grad lr

def updateTwoSteps (w g1 g2 lr : ℚ) : ℚ :=
  rationalUpdate (rationalUpdate w g1 lr) g2 lr

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem grid_node_additive (k1 k2 step : ℚ) :
    gridNode (k1 + k2) step = gridNode k1 step + gridNode k2 step := by
  unfold gridNode
  ring

theorem grid_node_commutative (k step : ℚ) :
    gridNode k step = gridNode step k := by
  unfold gridNode
  ring

theorem base9_step_nine_is_one :
    gridNode 9 STEP_B9 = 1 := by
  unfold gridNode STEP_B9
  norm_num

theorem base9_step_thirty_six_is_four :
    gridNode U9_Q STEP_B9 = 4 := by
  unfold gridNode U9_Q STEP_B9
  norm_num

theorem base9_step_theta_is_u9 :
    gridNode THETA9_Q STEP_B9 = U9_Q := by
  unfold gridNode THETA9_Q STEP_B9 U9_Q
  norm_num

theorem update_from_node (k grad lr step : ℚ) :
    projectedUpdate k grad lr step = k * step - lr * grad := by
  unfold projectedUpdate rationalUpdate gridNode
  ring

theorem zero_gradient_update (w lr : ℚ) :
    rationalUpdate w 0 lr = w := by
  unfold rationalUpdate
  ring

theorem zero_lr_update (w grad : ℚ) :
    rationalUpdate w grad 0 = w := by
  unfold rationalUpdate
  ring

theorem two_steps_closed_form (w g1 g2 lr : ℚ) :
    updateTwoSteps w g1 g2 lr = w - lr * (g1 + g2) := by
  unfold updateTwoSteps rationalUpdate
  ring

theorem sequential_gradient_linearity (w g1 g2 lr : ℚ) :
    rationalUpdate w (g1 + g2) lr =
      rationalUpdate (rationalUpdate w g1 lr) g2 lr := by
  unfold rationalUpdate
  ring

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem base9_step_sixteen_is_phi9 :
    gridNode 16 STEP_B9 = PHI9_Q := by
  unfold gridNode STEP_B9 PHI9_Q
  norm_num

theorem base9_step_two_hundred_fifty_six_is_pi9 :
    gridNode 256 (STEP_B9 ^ 2) = PI9_Q := by
  unfold gridNode STEP_B9 PI9_Q
  norm_num

theorem update_from_phi9 (grad lr : ℚ) :
    rationalUpdate PHI9_Q grad lr = PHI9_Q - lr * grad := by
  unfold rationalUpdate
  ring

-- ============================================================
-- 4. EXTENSIONS: GRID NODE
-- ============================================================

theorem node_zero_left (step : ℚ) :
    gridNode 0 step = 0 := by
  unfold gridNode
  ring

theorem node_zero_right (k : ℚ) :
    gridNode k 0 = 0 := by
  unfold gridNode
  ring

theorem node_one_left (step : ℚ) :
    gridNode 1 step = step := by
  unfold gridNode
  ring

theorem node_one_right (k : ℚ) :
    gridNode k 1 = k := by
  unfold gridNode
  ring

theorem node_negative_step (k step : ℚ) :
    gridNode k (-step) = -gridNode k step := by
  unfold gridNode
  ring

theorem node_negative_k (k step : ℚ) :
    gridNode (-k) step = -gridNode k step := by
  unfold gridNode
  ring

theorem node_associative (k m step : ℚ) :
    gridNode (k * m) step = k * gridNode m step := by
  unfold gridNode
  ring

-- ============================================================
-- 5. EXTENSIONS: RATIONAL UPDATE
-- ============================================================

theorem update_w_zero (grad lr : ℚ) :
    rationalUpdate 0 grad lr = -lr * grad := by
  unfold rationalUpdate
  ring

theorem update_lr_one (w grad : ℚ) :
    rationalUpdate w grad 1 = w - grad := by
  unfold rationalUpdate
  ring

theorem update_grad_one (w lr : ℚ) :
    rationalUpdate w 1 lr = w - lr := by
  unfold rationalUpdate
  ring

-- ============================================================
-- 6. EXTENSIONS: PROJECTED UPDATE
-- ============================================================

theorem projected_grad_zero (k lr step : ℚ) :
    projectedUpdate k 0 lr step = k * step := by
  unfold projectedUpdate rationalUpdate gridNode
  ring

theorem projected_lr_zero (k grad step : ℚ) :
    projectedUpdate k grad 0 step = k * step := by
  unfold projectedUpdate rationalUpdate gridNode
  ring

theorem projected_step_zero (k grad lr : ℚ) :
    projectedUpdate k grad lr 0 = -lr * grad := by
  unfold projectedUpdate rationalUpdate gridNode
  ring

theorem projected_k_zero (grad lr step : ℚ) :
    projectedUpdate 0 grad lr step = -lr * grad := by
  unfold projectedUpdate rationalUpdate gridNode
  ring

-- ============================================================
-- 7. EXTENSIONS: TWO STEPS
-- ============================================================

theorem two_steps_g1_zero (w g2 lr : ℚ) :
    updateTwoSteps w 0 g2 lr = rationalUpdate w g2 lr := by
  unfold updateTwoSteps rationalUpdate
  ring

theorem two_steps_g2_zero (w g1 lr : ℚ) :
    updateTwoSteps w g1 0 lr = rationalUpdate w g1 lr := by
  unfold updateTwoSteps rationalUpdate
  ring

theorem two_steps_lr_zero (w g1 g2 : ℚ) :
    updateTwoSteps w g1 g2 0 = w := by
  unfold updateTwoSteps rationalUpdate
  ring

theorem two_steps_commutative (w g1 g2 lr : ℚ) :
    updateTwoSteps w g1 g2 lr = updateTwoSteps w g2 g1 lr := by
  unfold updateTwoSteps rationalUpdate
  ring

-- ============================================================
-- 8. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem step_b9_squared :
    STEP_B9 ^ 2 = 1 / 81 := by
  unfold STEP_B9
  norm_num

theorem node_81_step_squared :
    gridNode 81 (STEP_B9 ^ 2) = 1 := by
  unfold gridNode STEP_B9
  norm_num

theorem node_324_step_squared :
    gridNode 324 (STEP_B9 ^ 2) = 4 := by
  unfold gridNode STEP_B9
  norm_num

-- ============================================================
-- 9. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem STEP_pos : 0 < STEP_B9 := by
  unfold STEP_B9
  norm_num

theorem STEP_lt_one : STEP_B9 < 1 := by
  unfold STEP_B9
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem PHI9_gt_one : 1 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem PI9_pos : 0 < PI9_Q := by
  unfold PI9_Q
  norm_num

theorem PI9_gt_three : 3 < PI9_Q := by
  unfold PI9_Q
  norm_num

theorem U9_pos : 0 < U9_Q := by
  unfold U9_Q
  norm_num

theorem THETA9_pos : 0 < THETA9_Q := by
  unfold THETA9_Q
  norm_num

end CanonBase9.MLBase9

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `Robotics` module of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Robotics

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def THETA9_ROB : ℚ := 324
def FACTOR_H9 : ℚ := 16 / 9
def G_9 : ℚ := 81 / 10
def U9_Q : ℚ := 36

-- ============================================================
-- 2. DIFFERENTIAL KINEMATICS
-- ============================================================

def differentialKinematics (vL vR L : ℚ) : ℚ × ℚ :=
  ((vL + vR) / 2, (vR - vL) / L)

theorem differential_linear_velocity_symmetric (vL vR L : ℚ) :
    (differentialKinematics vL vR L).1 = (differentialKinematics vR vL L).1 := by
  unfold differentialKinematics
  dsimp
  ring

theorem differential_at_rest (L : ℚ) (_hL : L ≠ 0) :
    differentialKinematics 0 0 L = (0, 0) := by
  unfold differentialKinematics
  simp

-- ============================================================
-- 3. SQUARED 2D INVERSE KINEMATICS
-- ============================================================

def inverseKinematics2DSquared (x y L1 L2 : ℚ) : ℚ × ℚ :=
  (((x ^ 2 + y ^ 2) - L1 ^ 2 - L2 ^ 2) / (2 * L1 * L2),
   1 - (((x ^ 2 + y ^ 2) - L1 ^ 2 - L2 ^ 2) / (2 * L1 * L2)) ^ 2)

theorem inverse2D_cos_squared_sum_one (x y L1 L2 : ℚ)
    (_hL1 : L1 ≠ 0) (_hL2 : L2 ≠ 0) :
    (inverseKinematics2DSquared x y L1 L2).1 ^ 2 +
      (inverseKinematics2DSquared x y L1 L2).2 = 1 := by
  unfold inverseKinematics2DSquared
  dsimp
  ring_nf

theorem inverse2D_r2_zero (L1 L2 : ℚ) (_hL1 : L1 ≠ 0) (_hL2 : L2 ≠ 0) :
    (inverseKinematics2DSquared 0 0 L1 L2).1 =
      (-(L1 ^ 2) - L2 ^ 2) / (2 * L1 * L2) := by
  unfold inverseKinematics2DSquared
  dsimp
  ring_nf

-- ============================================================
-- 4. DC MOTOR AND LINEAR ACTUATOR
-- ============================================================

def dcMotorSpeed (V I R Ke : ℚ) : ℚ :=
  (V - R * I) / Ke

def linearActuatorForce (P A : ℚ) : ℚ :=
  P * A

theorem dc_motor_at_stall (R I Ke : ℚ) (hKe : Ke ≠ 0) :
    dcMotorSpeed (R * I) I R Ke = 0 := by
  unfold dcMotorSpeed
  field_simp [hKe]
  ring_nf

theorem actuator_force_commutative (P A : ℚ) :
    linearActuatorForce P A = linearActuatorForce A P := by
  unfold linearActuatorForce
  ring

-- ============================================================
-- 5. NANOARY ENCODER RESOLUTION
-- ============================================================

def encoderResolution9 (nBits : Nat) : ℚ :=
  THETA9_ROB / ((9 : ℚ) ^ nBits)

theorem encoder_zero_bits :
    encoderResolution9 0 = 324 := by
  unfold encoderResolution9 THETA9_ROB
  norm_num

theorem encoder_one_bit :
    encoderResolution9 1 = 36 := by
  unfold encoderResolution9 THETA9_ROB
  norm_num

-- ============================================================
-- 6. DISCRETE ODOMETRY (IN STEPS)
-- ============================================================

def odometryStep (x y theta v omega dt : ℚ) : ℚ × ℚ × ℚ :=
  let x' := x + v * dt
  let y' := y + v * dt
  let theta' := theta + omega * dt
  (x', y', theta')

theorem odometry_at_rest (x y theta dt : ℚ) :
    odometryStep x y theta 0 0 dt = (x, y, theta) := by
  unfold odometryStep
  dsimp
  ring_nf

-- ============================================================
-- 7. DISCRETE LINEAR INTERPOLATION
-- ============================================================

def discreteLinearInterpolation (q0 qf k n : ℚ) : ℚ :=
  q0 + (qf - q0) * (k / n)

theorem interpolation_at_zero (q0 qf n : ℚ) (hn : n ≠ 0) :
    discreteLinearInterpolation q0 qf 0 n = q0 := by
  unfold discreteLinearInterpolation
  field_simp [hn]
  ring_nf

theorem interpolation_at_one (q0 qf n : ℚ) (hn : n ≠ 0) :
    discreteLinearInterpolation q0 qf n n = qf := by
  unfold discreteLinearInterpolation
  field_simp [hn]
  ring_nf

-- ============================================================
-- 8. DISCRETE TRAPEZOIDAL PLANNING
-- ============================================================

def accelerationTime (vmax amax : ℚ) : ℚ :=
  vmax / amax

def accelerationDistance (amax tAccel : ℚ) : ℚ :=
  (1 / 2 : ℚ) * amax * (tAccel ^ 2)

def constantTime (d dAccel vmax : ℚ) : ℚ :=
  (d - 2 * dAccel) / vmax

def trapezoidalTotalTime (vmax amax d : ℚ) : ℚ :=
  let tA := accelerationTime vmax amax
  let dA := accelerationDistance amax tA
  let tC := constantTime d dA vmax
  2 * tA + tC

theorem trapezoidal_zero_distance (vmax amax : ℚ) :
    trapezoidalTotalTime vmax amax 0 =
      2 * (vmax / amax) +
        ((0 - 2 * ((1 / 2 : ℚ) * amax * ((vmax / amax) ^ 2))) / vmax) := by
  unfold trapezoidalTotalTime accelerationTime accelerationDistance constantTime
  dsimp

end CanonBase9.Robotics

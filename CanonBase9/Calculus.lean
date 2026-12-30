import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Module `Calculus` of the Canon Base 9 framework in exact arithmetic (`ℚ` and `ℤ`).
-/

namespace CanonBase9.Calculus

-- ============================================================
-- 1. HELICAL CALCULUS CONSTANTS (CH9)
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PSI9_Q : ℚ := 3 / 16
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def ZERO9 : ℚ := 1
def E9_CALC : ℚ := 9
def TRIG_FACTOR : ℚ := 9 / 8
def STEP_9 : ℤ := 36
def H_9 : ℚ := 36
def CS9_Q : ℚ := 342

-- ============================================================
-- 2. RADIAL AND ANGULAR SCALE FACTORS
-- ============================================================

def radialFactor (k : ℤ) : ℚ := PHI9_Q ^ k

def angularFactor (m : ℤ) : ℚ := PHI9_Q ^ m

theorem radial_factor_zero :
    radialFactor 0 = 1 := by
  unfold radialFactor
  simp

theorem radial_factor_one :
    radialFactor 1 = 16 / 9 := by
  unfold radialFactor PHI9_Q
  norm_num

theorem radial_angular_relation (m : ℤ) :
    radialFactor (9 * m) = (angularFactor m) ^ 9 := by
  unfold radialFactor angularFactor
  rw [zpow_mul, zpow_comm]
  rfl

-- ============================================================
-- 3. HELICAL DISCRETE DERIVATIVE AND INTEGRAL IN Q
-- ============================================================

/-- Multiplicative incremental quotient (discrete helical derivative at step `k`). -/
def helicalQuotient (f_next f_curr : ℚ) : ℚ :=
  f_next / f_curr

/-- Discrete derivative of a constant `C ≠ 0`: `C / C = 1 = 0₉`. -/
theorem constant_discrete_derivative (C : ℚ) (hC : C ≠ 0) :
    helicalQuotient C C = ZERO9 := by
  unfold helicalQuotient ZERO9
  exact div_self hC

/-- Discrete derivative of the spiral `r(k) = r₀ · φ₉^k`: `r(k+1) / r(k) = φ₉`. -/
theorem spiral_discrete_derivative (r0 : ℚ) (hr0 : r0 ≠ 0) (k : ℕ) :
    helicalQuotient (r0 * PHI9_Q ^ (k + 1)) (r0 * PHI9_Q ^ k) = PHI9_Q := by
  unfold helicalQuotient PHI9_Q
  have hphi : (16 / 9 : ℚ) ≠ 0 := by norm_num
  rw [pow_succ]
  field_simp [hr0, hphi]

/-- Exact helical chain rule at discrete step `k`. -/
def helicalChainRule (df_du dg_dtheta : ℚ) (k : ℤ) : ℚ :=
  df_du * dg_dtheta * radialFactor k

theorem chain_rule_k0 (df_du dg_dtheta : ℚ) :
    helicalChainRule df_du dg_dtheta 0 = df_du * dg_dtheta := by
  unfold helicalChainRule radialFactor
  simp

/-- Telescoping sum (discrete integral) of differences `Δf_i = f(i+1) - f(i)` over `N` steps. -/
def discreteIntegral (f : ℕ → ℚ) (N : ℕ) : ℚ :=
  ((List.range N).map (fun i => f (i + 1) - f i)).sum

theorem discrete_fundamental_theorem (f : ℕ → ℚ) (N : ℕ) :
    discreteIntegral f N = f N - f 0 := by
  unfold discreteIntegral
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp

-- ============================================================
-- 4. BASIC DIFFERENTIAL EQUATION AND EXACT KINEMATICS IN Q
-- ============================================================

def basicDifferentialEq (C : ℚ) (exp : ℤ) : ℚ :=
  C * (E9_CALC ^ exp)

theorem ode_exp_zero (C : ℚ) :
    basicDifferentialEq C 0 = C := by
  unfold basicDifferentialEq
  simp

theorem ode_next_step (C : ℚ) (n : ℕ) :
    basicDifferentialEq C ((n + 1 : ℕ) : ℤ) =
      9 * basicDifferentialEq C ((n : ℕ) : ℤ) := by
  unfold basicDifferentialEq E9_CALC
  simp only [Nat.cast_add, Nat.cast_one, zpow_add_one₀ (by norm_num : (9 : ℚ) ≠ 0)]
  ring

/-- Discrete radial velocity at step `k`: `Δr_k = r₀ · φ₉^k · (φ₉ - 1)`. -/
def radialVelocityCH9 (r0 : ℚ) (k : ℕ) : ℚ :=
  r0 * PHI9_Q ^ (k + 1) - r0 * PHI9_Q ^ k

/-- Discrete radial acceleration at step `k`: `Δ²r_k = r(k+2) - 2r(k+1) + r(k)`. -/
def radialAccelerationCH9 (r0 : ℚ) (k : ℕ) : ℚ :=
  r0 * PHI9_Q ^ (k + 2) - 2 * (r0 * PHI9_Q ^ (k + 1)) + r0 * PHI9_Q ^ k

theorem radial_acceleration_formula (r0 : ℚ) (k : ℕ) :
    radialAccelerationCH9 r0 k = r0 * PHI9_Q ^ k * (PHI9_Q - 1) ^ 2 := by
  unfold radialAccelerationCH9
  rw [pow_succ, pow_succ]
  ring

/-- Squared helical distance in `ℚ` (avoiding irrational roots). -/
def helicalDistanceSq (r1 t1 r2 t2 : ℚ) : ℚ :=
  (r2 - r1) ^ 2 + (r2 * t2 - r1 * t1) ^ 2

theorem helical_distance_sq_nonneg (r1 t1 r2 t2 : ℚ) :
    0 ≤ helicalDistanceSq r1 t1 r2 t2 := by
  unfold helicalDistanceSq
  positivity

end CanonBase9.Calculus

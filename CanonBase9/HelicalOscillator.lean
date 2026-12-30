import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `HelicalOscillator` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Canonical constants: ANGULAR_PERIOD_9, ANGULAR_STEP_9, N_STEPS_PER_CYCLE,
  OMEGA_9, PHI9_Q.
- Scalar radial energy, kinetic energy, and total energy.
- Scalar angular momentum and helical frequency.
- Properties and limit cases of each magnitude.
- Relations between constants and order bounds.
- Everything in ℚ and ℕ, without floats, without `sqrt`, without real `sin`/`cos`.
-/

namespace CanonBase9.HelicalOscillator

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def ANGULAR_PERIOD_9 : ℚ := 324
def ANGULAR_STEP_9 : ℚ := 36
def N_STEPS_PER_CYCLE : Nat := 9
def OMEGA_9 : ℚ := 2
def PHI9_Q : ℚ := 16 / 9

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def scalarRadialEnergy (r : ℚ) : ℚ :=
  r ^ 2

def scalarKineticEnergy (v : ℚ) : ℚ :=
  (1 / 2) * (v ^ 2)

def scalarTotalEnergy (r v : ℚ) : ℚ :=
  scalarKineticEnergy v + scalarRadialEnergy r

def scalarAngularMomentum (r : ℚ) : ℚ :=
  (r ^ 2) * ANGULAR_STEP_9

def helicalFrequency : ℚ :=
  1 / ANGULAR_PERIOD_9

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem cycles_per_period :
    N_STEPS_PER_CYCLE * ANGULAR_STEP_9 = ANGULAR_PERIOD_9 := by
  unfold N_STEPS_PER_CYCLE ANGULAR_STEP_9 ANGULAR_PERIOD_9
  norm_num

theorem total_energy_at_rest (r : ℚ) :
    scalarTotalEnergy r 0 = r ^ 2 := by
  unfold scalarTotalEnergy scalarKineticEnergy scalarRadialEnergy
  ring

theorem angular_momentum_at_zero :
    scalarAngularMomentum 0 = 0 := by
  unfold scalarAngularMomentum
  ring

theorem frequency_times_period :
    helicalFrequency * ANGULAR_PERIOD_9 = 1 := by
  unfold helicalFrequency ANGULAR_PERIOD_9
  norm_num

-- ============================================================
-- 4. EXTENSIONS: RADIAL ENERGY
-- ============================================================

theorem radial_energy_zero :
    scalarRadialEnergy 0 = 0 := by
  unfold scalarRadialEnergy
  ring

theorem radial_energy_one :
    scalarRadialEnergy 1 = 1 := by
  unfold scalarRadialEnergy
  norm_num

theorem radial_energy_minus_one :
    scalarRadialEnergy (-1) = 1 := by
  unfold scalarRadialEnergy
  norm_num

theorem radial_energy_symmetric (r : ℚ) :
    scalarRadialEnergy r = scalarRadialEnergy (-r) := by
  unfold scalarRadialEnergy
  ring

theorem radial_energy_nonneg (r : ℚ) :
    0 ≤ scalarRadialEnergy r := by
  unfold scalarRadialEnergy
  exact sq_nonneg r

theorem radial_energy_product (r s : ℚ) :
    scalarRadialEnergy (r * s) =
      scalarRadialEnergy r * scalarRadialEnergy s := by
  unfold scalarRadialEnergy
  ring

-- ============================================================
-- 5. EXTENSIONS: KINETIC ENERGY
-- ============================================================

theorem kinetic_energy_zero :
    scalarKineticEnergy 0 = 0 := by
  unfold scalarKineticEnergy
  ring

theorem kinetic_energy_one :
    scalarKineticEnergy 1 = 1 / 2 := by
  unfold scalarKineticEnergy
  norm_num

theorem kinetic_energy_symmetric (v : ℚ) :
    scalarKineticEnergy v = scalarKineticEnergy (-v) := by
  unfold scalarKineticEnergy
  ring

theorem kinetic_energy_nonneg (v : ℚ) :
    0 ≤ scalarKineticEnergy v := by
  unfold scalarKineticEnergy
  have h : 0 ≤ v ^ 2 := sq_nonneg v
  have h2 : (0 : ℚ) ≤ 1 / 2 := by norm_num
  exact mul_nonneg h2 h

theorem kinetic_energy_over_radial (v : ℚ) :
    scalarKineticEnergy v = (1 / 2) * scalarRadialEnergy v := by
  unfold scalarKineticEnergy scalarRadialEnergy
  ring

-- ============================================================
-- 6. EXTENSIONS: TOTAL ENERGY
-- ============================================================

theorem total_energy_zero :
    scalarTotalEnergy 0 0 = 0 := by
  unfold scalarTotalEnergy scalarKineticEnergy scalarRadialEnergy
  ring

theorem total_energy_nonneg (r v : ℚ) :
    0 ≤ scalarTotalEnergy r v := by
  unfold scalarTotalEnergy
  have hr := radial_energy_nonneg r
  have hv := kinetic_energy_nonneg v
  linarith

theorem total_energy_form (r v : ℚ) :
    scalarTotalEnergy r v = (1 / 2) * v ^ 2 + r ^ 2 := by
  unfold scalarTotalEnergy scalarKineticEnergy scalarRadialEnergy
  ring

theorem total_energy_equal (r : ℚ) :
    scalarTotalEnergy r r = (3 / 2) * r ^ 2 := by
  unfold scalarTotalEnergy scalarKineticEnergy scalarRadialEnergy
  ring

-- ============================================================
-- 7. EXTENSIONS: ANGULAR MOMENTUM
-- ============================================================

theorem angular_momentum_one :
    scalarAngularMomentum 1 = 36 := by
  unfold scalarAngularMomentum ANGULAR_STEP_9
  norm_num

theorem angular_momentum_symmetric (r : ℚ) :
    scalarAngularMomentum r = scalarAngularMomentum (-r) := by
  unfold scalarAngularMomentum
  ring

-- ============================================================
-- 8. EXTENSIONS: HELICAL FREQUENCY
-- ============================================================

theorem frequency_value :
    helicalFrequency = 1 / 324 := by
  unfold helicalFrequency ANGULAR_PERIOD_9
  norm_num

theorem frequency_positive :
    0 < helicalFrequency := by
  unfold helicalFrequency ANGULAR_PERIOD_9
  norm_num

-- ============================================================
-- 9. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem period_is_nine_times_step :
    ANGULAR_PERIOD_9 = 9 * ANGULAR_STEP_9 := by
  unfold ANGULAR_PERIOD_9 ANGULAR_STEP_9
  norm_num

theorem omega_times_period :
    OMEGA_9 * ANGULAR_PERIOD_9 = 648 := by
  unfold OMEGA_9 ANGULAR_PERIOD_9
  norm_num

-- ============================================================
-- 10. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem STEP_pos : 0 < ANGULAR_STEP_9 := by
  unfold ANGULAR_STEP_9
  norm_num

theorem PERIOD_pos : 0 < ANGULAR_PERIOD_9 := by
  unfold ANGULAR_PERIOD_9
  norm_num

theorem OMEGA_pos : 0 < OMEGA_9 := by
  unfold OMEGA_9
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

end CanonBase9.HelicalOscillator

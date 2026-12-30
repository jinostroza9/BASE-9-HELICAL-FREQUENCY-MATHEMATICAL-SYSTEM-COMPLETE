import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `Cosmology` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Cosmology

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def H0_9 : ℚ := 1 / 9
def G_9 : ℚ := 81 / 256
def C_9 : ℚ := 9
def T_CMB_9 : ℚ := 9 / 4

def OMEGA_MATTER : ℚ := 1 / 4
def OMEGA_RADIATION : ℚ := 0
def OMEGA_VACUUM : ℚ := 3 / 4
def OMEGA_TOTAL : ℚ := 1
def N_SPECTRAL : ℚ := 1
def X_HYDROGEN : ℚ := 3 / 4
def Y_HELIUM : ℚ := 1 / 4

def criticalDensity (H : ℚ := H0_9) (G : ℚ := G_9) : ℚ :=
  3 * (H ^ 2) / (8 * PI9_Q * G)

def densityParameter (rho rho_c : ℚ) : ℚ :=
  rho / rho_c

def friedmannEquation (a rho : ℚ) (k : ℤ := 0) (Lambda : ℚ := 0)
    (G : ℚ := G_9) (c : ℚ := C_9) : ℚ :=
  (8 * PI9_Q * G / 3) * rho - (k : ℚ) * (c ^ 2) / (a ^ 2) + Lambda * (c ^ 2) / 3

def vacuumScaleFactor (exponent : ℤ := 0) : ℚ :=
  (9 : ℚ) ^ exponent

def radiationScaleFactorSq (t : ℚ) (t0 : ℚ := 1) : ℚ :=
  t / t0

def universeAge (H0 : ℚ := H0_9) : ℚ :=
  1 / H0

def redshift (a : ℚ) : ℚ :=
  1 / a - 1

def scaleFactorFromZ (z : ℚ) : ℚ :=
  1 / (1 + z)

def recessionVelocity (z : ℚ) (c : ℚ := C_9) : ℚ :=
  c * z

def universeTemperature (a : ℚ) (T0 : ℚ := T_CMB_9) : ℚ :=
  T0 / a

def energyDensity9 (_H0 : ℚ := H0_9)
    (Lambda : ℚ := 3 * (H0_9 ^ 2) / (C_9 ^ 2)) : ℚ :=
  Lambda * (C_9 ^ 2) / (8 * PI9_Q * G_9)

def densityScaling (rho0 a : ℚ) (intExponent : ℤ) : ℚ :=
  rho0 * (a ^ intExponent)

def correlationFunction (r r0 : ℚ := 1) (n : ℤ := 2) : ℚ :=
  (r / r0) ^ (-n)

def powerSpectrum (k : ℚ) (n : ℤ := 1) : ℚ :=
  k ^ n

def particleHorizon (t : ℚ) (c : ℚ := C_9) : ℚ :=
  c * t

def eventHorizon (H0 : ℚ := H0_9) (c : ℚ := C_9) : ℚ :=
  c / H0

def comovingDistance (z : ℚ) (H0 : ℚ := H0_9) (c : ℚ := C_9) : ℚ :=
  (c / H0) * z

def conformalTime (a : ℚ) (H0 : ℚ := H0_9) : ℚ :=
  -(1 : ℚ) / (H0 * a)

theorem canonical_densities_sum :
    OMEGA_MATTER + OMEGA_RADIATION + OMEGA_VACUUM = OMEGA_TOTAL := by
  unfold OMEGA_MATTER OMEGA_RADIATION OMEGA_VACUUM OMEGA_TOTAL
  norm_num

theorem primordial_abundances_sum :
    X_HYDROGEN + Y_HELIUM = 1 := by
  unfold X_HYDROGEN Y_HELIUM
  norm_num

theorem canonical_universe_age :
    universeAge H0_9 = 9 := by
  unfold universeAge H0_9
  norm_num

theorem canonical_event_horizon :
    eventHorizon H0_9 C_9 = 81 := by
  unfold eventHorizon H0_9 C_9
  norm_num

theorem canonical_critical_density :
    criticalDensity H0_9 G_9 = 1 / 216 := by
  unfold criticalDensity H0_9 G_9 PI9_Q
  norm_num

theorem canonical_energy_density9 :
    energyDensity9 H0_9 (3 * (H0_9 ^ 2) / (C_9 ^ 2)) = 1 / 216 := by
  unfold energyDensity9 H0_9 C_9 PI9_Q G_9
  norm_num

theorem vacuum_scale_factor_zero :
    vacuumScaleFactor 0 = 1 := by
  unfold vacuumScaleFactor
  norm_num

theorem radiation_scale_factor_sq_one :
    radiationScaleFactorSq 1 1 = 1 := by
  unfold radiationScaleFactorSq
  norm_num

theorem redshift_of_one_half :
    redshift (1 / 2) = 1 := by
  unfold redshift
  norm_num

theorem scale_factor_from_z_one :
    scaleFactorFromZ 1 = 1 / 2 := by
  unfold scaleFactorFromZ
  norm_num

theorem recession_velocity_z_one_ninth :
    recessionVelocity (1 / 9) C_9 = 1 := by
  unfold recessionVelocity C_9
  norm_num

theorem universe_temperature_at_one :
    universeTemperature 1 T_CMB_9 = 9 / 4 := by
  unfold universeTemperature T_CMB_9
  norm_num

theorem particle_horizon_at_one :
    particleHorizon 1 C_9 = 9 := by
  unfold particleHorizon C_9
  norm_num

theorem comoving_distance_z_one :
    comovingDistance 1 H0_9 C_9 = 81 := by
  unfold comovingDistance H0_9 C_9
  norm_num

theorem conformal_time_at_one :
    conformalTime 1 H0_9 = -9 := by
  unfold conformalTime H0_9
  norm_num

theorem flat_empty_friedmann_zero :
    friedmannEquation 1 0 0 0 = 0 := by
  unfold friedmannEquation
  norm_num

theorem critical_density_parameter :
    densityParameter (1 / 216) (criticalDensity H0_9 G_9) = 1 := by
  unfold densityParameter criticalDensity H0_9 G_9 PI9_Q
  norm_num

theorem canonical_power_spectrum (k : ℚ) :
    powerSpectrum k 1 = k := by
  unfold powerSpectrum
  simp

end CanonBase9.Cosmology
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Geophysics

def R_T_9 : ℚ := 729
def M_T_9 : ℚ := 531441
def G_9 : ℚ := 81 / 256
def G_T_9 : ℚ := 9
def RHO_T_9 : ℚ := 9
def OMEGA_T_9 : ℚ := 1 / 9
def C_S9_GEO : ℚ := 342
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def sWaveVelocitySquared : ℚ :=
  (C_S9_GEO ^ 2) / 3

def travelTime (distance : ℚ) (velocity : ℚ := C_S9_GEO) : ℚ :=
  distance / velocity

def magneticDeclinationSquared (Bx By : ℚ) : ℚ :=
  (By / Bx) ^ 2

def geothermalFlux (K : ℚ) (dT_dz : ℚ := 1 / 9) : ℚ :=
  -K * dT_dz

def rayleighNumber (alpha rho g dT d kappa eta : ℚ) : ℚ :=
  alpha * rho * g * dT * (d ^ 3) / (kappa * eta)

def geodesicDistanceSquared (dr r dtheta : ℚ) : ℚ :=
  (dr ^ 2) + (r ^ 2) * (dtheta ^ 2)

def continentalDrift (k : ℤ) (v0 : ℚ := G_T_9) : ℚ :=
  v0 * (PHI9_Q ^ k)

def planeRadius9 (k : ℤ) : ℚ :=
  R_T_9 * (PHI9_Q ^ k)

theorem vp_vs_squared_is_three :
    (C_S9_GEO ^ 2) / sWaveVelocitySquared = 3 := by
  unfold sWaveVelocitySquared C_S9_GEO
  norm_num

theorem one_second_canon_travel :
    travelTime C_S9_GEO C_S9_GEO = 1 := by
  unfold travelTime C_S9_GEO
  norm_num

theorem drift_k_zero (v0 : ℚ) :
    continentalDrift (0 : ℤ) v0 = v0 := by
  unfold continentalDrift
  simp

theorem plane_radius_k_zero :
    planeRadius9 (0 : ℤ) = R_T_9 := by
  unfold planeRadius9
  simp

theorem earth_mass_is_radius_squared :
    M_T_9 = R_T_9 ^ 2 := by
  unfold M_T_9 R_T_9
  norm_num

theorem geothermal_flux_canon_gradient (K : ℚ) :
    geothermalFlux K (1 / 9) = -K / 9 := by
  rw [geothermalFlux, div_eq_mul_inv]
  ring

end CanonBase9.Geophysics
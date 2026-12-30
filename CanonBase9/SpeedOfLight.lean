import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.SpeedOfLight

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def C9_Q : ℚ := 9
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def N09_Q : ℚ := 9 / 10
def H9_Q : ℚ := 81 / 16

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def speedOfLightSquared : ℚ :=
  C9_Q * C9_Q

def lightTravelTime (d9 : ℚ) : ℚ :=
  d9 / C9_Q

def lightTravelDistance (t9 : ℚ) : ℚ :=
  C9_Q * t9

def lightWavelength (f9 : ℚ) : ℚ :=
  C9_Q / f9

def lorentzFactorSquared (v9 : ℚ) : ℚ :=
  1 / (1 - (v9 * v9) / (C9_Q * C9_Q))

def restEnergy (m9 : ℚ) : ℚ :=
  m9 * C9_Q * C9_Q

def totalEnergySquared (m9 v9 : ℚ) : ℚ :=
  lorentzFactorSquared v9 * m9 * m9 * C9_Q * C9_Q * C9_Q * C9_Q

def momentumSquared (m9 v9 : ℚ) : ℚ :=
  lorentzFactorSquared v9 * m9 * m9 * v9 * v9

def photonEnergy (f9 : ℚ) : ℚ :=
  H9_Q * f9

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem c9_consistent_with_parameters :
    THETA9_Q / 36 = C9_Q ∧ 10 * N09_Q = C9_Q ∧ U9_Q / 4 = C9_Q := by
  unfold THETA9_Q N09_Q U9_Q C9_Q
  norm_num

theorem c9_squared_equals_81 :
    speedOfLightSquared = 81 := by
  unfold speedOfLightSquared C9_Q
  norm_num

theorem light_time_and_distance_inverse (t9 : ℚ) :
    lightTravelTime (lightTravelDistance t9) = t9 := by
  unfold lightTravelTime lightTravelDistance C9_Q
  norm_num

theorem unit_rest_energy :
    restEnergy 1 = 81 := by
  unfold restEnergy C9_Q
  norm_num

-- ============================================================
-- 4. EXTENSIONS: TRAVEL TIME AND DISTANCE
-- ============================================================

theorem light_distance_and_time_inverse (d9 : ℚ) :
    lightTravelDistance (lightTravelTime d9) = d9 := by
  unfold lightTravelDistance lightTravelTime C9_Q
  ring

theorem zero_travel_time :
    lightTravelTime 0 = 0 := by
  unfold lightTravelTime C9_Q
  norm_num

theorem zero_travel_distance :
    lightTravelDistance 0 = 0 := by
  unfold lightTravelDistance C9_Q
  norm_num

theorem travel_time_81 :
    lightTravelTime 81 = 9 := by
  unfold lightTravelTime C9_Q
  norm_num

theorem travel_distance_9 :
    lightTravelDistance 9 = 81 := by
  unfold lightTravelDistance C9_Q
  norm_num

-- ============================================================
-- 5. EXTENSIONS: LIGHT WAVELENGTH
-- ============================================================

theorem wavelength_9 :
    lightWavelength 9 = 1 := by
  unfold lightWavelength C9_Q
  norm_num

theorem wavelength_1 :
    lightWavelength 1 = 9 := by
  unfold lightWavelength C9_Q
  norm_num

theorem wavelength_81 :
    lightWavelength 81 = 1 / 9 := by
  unfold lightWavelength C9_Q
  norm_num

theorem wavelength_times_frequency (f9 : ℚ) (hf : f9 ≠ 0) :
    lightWavelength f9 * f9 = C9_Q := by
  unfold lightWavelength
  field_simp [hf]

-- ============================================================
-- 6. EXTENSIONS: LORENTZ FACTOR SQUARED
-- ============================================================

theorem lorentz_squared_at_rest :
    lorentzFactorSquared 0 = 1 := by
  unfold lorentzFactorSquared C9_Q
  norm_num

theorem lorentz_squared_nonzero_denominator (v9 : ℚ)
    (hv : v9 * v9 ≠ C9_Q * C9_Q) :
    1 - (v9 * v9) / (C9_Q * C9_Q) ≠ 0 := by
  unfold C9_Q at hv ⊢
  norm_num at hv ⊢
  intro h
  have h1 : (v9 * v9) / 81 = 1 := by linarith
  have h2 : v9 * v9 = 81 := by
    field_simp at h1
    linarith
  exact hv h2

theorem lorentz_squared_v3 :
    lorentzFactorSquared 3 = 9 / 8 := by
  unfold lorentzFactorSquared C9_Q
  norm_num

-- ============================================================
-- 7. EXTENSIONS: REST ENERGY
-- ============================================================

theorem zero_rest_energy :
    restEnergy 0 = 0 := by
  unfold restEnergy C9_Q
  norm_num

theorem rest_energy_two :
    restEnergy 2 = 162 := by
  unfold restEnergy C9_Q
  norm_num

theorem rest_energy_form (m9 : ℚ) :
    restEnergy m9 = 81 * m9 := by
  unfold restEnergy C9_Q
  ring

theorem additive_rest_energy (m1 m2 : ℚ) :
    restEnergy (m1 + m2) = restEnergy m1 + restEnergy m2 := by
  unfold restEnergy
  ring

-- ============================================================
-- 8. EXTENSIONS: TOTAL ENERGY SQUARED
-- ============================================================

theorem total_energy_at_rest (m9 : ℚ) :
    totalEnergySquared m9 0 = (restEnergy m9) ^ 2 := by
  unfold totalEnergySquared lorentzFactorSquared restEnergy C9_Q
  norm_num
  ring

theorem total_energy_zero_mass (v9 : ℚ) :
    totalEnergySquared 0 v9 = 0 := by
  unfold totalEnergySquared lorentzFactorSquared C9_Q
  norm_num

-- ============================================================
-- 9. EXTENSIONS: MOMENTUM SQUARED
-- ============================================================

theorem momentum_zero_velocity (m9 : ℚ) :
    momentumSquared m9 0 = 0 := by
  unfold momentumSquared lorentzFactorSquared C9_Q
  norm_num

theorem momentum_zero_mass (v9 : ℚ) :
    momentumSquared 0 v9 = 0 := by
  unfold momentumSquared lorentzFactorSquared C9_Q
  norm_num

-- ============================================================
-- 10. EXTENSIONS: PHOTON ENERGY
-- ============================================================

theorem zero_photon_energy :
    photonEnergy 0 = 0 := by
  unfold photonEnergy H9_Q
  norm_num

theorem unit_photon_energy :
    photonEnergy 1 = 81 / 16 := by
  unfold photonEnergy H9_Q
  norm_num

theorem photon_energy_16 :
    photonEnergy 16 = 81 := by
  unfold photonEnergy H9_Q
  norm_num

theorem photon_energy_form (f9 : ℚ) :
    photonEnergy f9 = (81 / 16) * f9 := by
  unfold photonEnergy H9_Q
  ring

theorem additive_photon_energy (f1 f2 : ℚ) :
    photonEnergy (f1 + f2) = photonEnergy f1 + photonEnergy f2 := by
  unfold photonEnergy
  ring

-- ============================================================
-- 11. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem theta9_equals_nine_times_u9 :
    THETA9_Q = 9 * U9_Q := by
  unfold THETA9_Q U9_Q
  norm_num

theorem n09_value :
    N09_Q = 9 / 10 := by
  unfold N09_Q
  rfl

theorem h9_value :
    H9_Q = 81 / 16 := by
  unfold H9_Q
  rfl

-- ============================================================
-- 12. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem C9_pos : 0 < C9_Q := by
  unfold C9_Q
  norm_num

theorem THETA9_pos : 0 < THETA9_Q := by
  unfold THETA9_Q
  norm_num

theorem U9_pos : 0 < U9_Q := by
  unfold U9_Q
  norm_num

theorem N09_pos : 0 < N09_Q := by
  unfold N09_Q
  norm_num

theorem N09_lt_one : N09_Q < 1 := by
  unfold N09_Q
  norm_num

theorem H9_pos : 0 < H9_Q := by
  unfold H9_Q
  norm_num

theorem speed_squared_pos : 0 < speedOfLightSquared := by
  unfold speedOfLightSquared C9_Q
  norm_num

end CanonBase9.SpeedOfLight

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Energy

def C_9 : ℚ := 9
def G_9 : ℚ := 81 / 10
def EMISSION_FACTOR_9 : ℚ := 5 / 10
def SOLAR_EFFICIENCY_9 : ℚ := 2 / 10
def CP_9 : ℚ := 4 / 10
def HYDRO_EFFICIENCY_9 : ℚ := 9 / 10
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def solarPower (irradiance area : ℚ) (efficiency : ℚ := SOLAR_EFFICIENCY_9) : ℚ :=
  irradiance * area * efficiency

def irradianceSquared (I0 : ℚ) (k : ℤ) : ℚ :=
  (I0 ^ 2) * (PHI9_Q ^ (2 * k))

def betzLimit : ℚ :=
  16 / 27

def optimalSpeed (inletSpeed : ℚ) : ℚ :=
  (2 / 3 : ℚ) * inletSpeed

def windPower (rho A v : ℚ) (Cp : ℚ := CP_9) : ℚ :=
  (1 / 2 : ℚ) * rho * A * (v ^ 3) * Cp

def nuclearEnergy (mass : ℚ) (c : ℚ := C_9) : ℚ :=
  mass * (c ^ 2)

def energySavings (eBefore eAfter : ℚ) : ℚ :=
  (eBefore - eAfter) / eBefore

theorem fission_energy_mass_one :
    nuclearEnergy 1 C_9 = 81 := by
  unfold nuclearEnergy C_9
  norm_num

theorem half_energy_savings :
    energySavings 10 5 = 1 / 2 := by
  unfold energySavings
  norm_num

theorem linear_optimal_speed (v : ℚ) :
    optimalSpeed (3 * v) = 2 * v := by
  unfold optimalSpeed
  ring

theorem irradiance_squared_k_zero (I0 : ℚ) :
    irradianceSquared I0 0 = I0 ^ 2 := by
  unfold irradianceSquared
  simp

theorem unit_solar_power :
    solarPower 1 1 1 = 1 := by
  unfold solarPower
  norm_num

theorem energy_savings_no_change (e : ℚ) (he : e ≠ 0) :
    energySavings e e = 0 := by
  unfold energySavings
  field_simp [he]
  ring

theorem g9_nine_tenths_c9 :
    G_9 = (9 / 10 : ℚ) * C_9 := by
  unfold G_9 C_9
  norm_num

end CanonBase9.Energy
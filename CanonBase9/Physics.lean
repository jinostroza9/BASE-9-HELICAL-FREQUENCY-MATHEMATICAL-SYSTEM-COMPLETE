import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Module `Physics` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Physics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def CS9_Q : ℚ := 342
def C9_Q : ℚ := 9
def H9_PLANCK : ℚ := 81 / 16
def G9 : ℚ := 81 / 256
def ALPHA9 : ℚ := 8 / 121
def K_B9 : ℚ := 81 / 16
def Z_AIR_9 : ℚ := CS9_Q

def helicalWavelength (f : ℚ) : ℚ := CS9_Q / f
def helicalPeriod (f : ℚ) : ℚ := 1 / f
def angularFrequency (f : ℚ) : ℚ := THETA9_Q * f
def wavenumber (f : ℚ) : ℚ := THETA9_Q / helicalWavelength f
def acousticImpedance (density : ℚ) : ℚ := density * CS9_Q
def acousticIntensity (pressure density : ℚ) : ℚ :=
  (pressure * pressure) / (2 * density * CS9_Q)
def acousticPower (intensity area : ℚ) : ℚ := intensity * area
def intensityLevel (I I0 : ℚ) : ℚ := F0_Q * (I / I0)
def pressureLevel (p p0 : ℚ) : ℚ := F0_Q * (p / p0)

def integerRadialFactor (k : ℤ) : ℚ := PHI9_Q ^ k

def binauralDoppler (f_src v_obs v_src : ℚ) (k : ℤ) : ℚ :=
  f_src * ((CS9_Q + v_obs) / (CS9_Q + v_src)) * integerRadialFactor k

def kineticEnergy (mass velocity : ℚ) (k : ℤ) : ℚ :=
  (1 / 2 : ℚ) * mass * (velocity * velocity) * integerRadialFactor k

def potentialEnergy (mass g height : ℚ) : ℚ := mass * g * height

def totalEnergy (mass velocity g height : ℚ) (k : ℤ) : ℚ :=
  kineticEnergy mass velocity k + potentialEnergy mass g height

def helicalNewtonForce (mass acceleration : ℚ) : ℚ := mass * acceleration
def linearMomentum (mass velocity : ℚ) : ℚ := mass * velocity
def restEnergy (mass : ℚ) : ℚ := mass * (C9_Q * C9_Q)

theorem wave_speed_coherence (f : ℚ) (hf : f ≠ 0) :
    angularFrequency f / wavenumber f = CS9_Q := by
  unfold angularFrequency wavenumber helicalWavelength THETA9_Q CS9_Q
  field_simp [hf]

theorem lambda_times_frequency (f : ℚ) (hf : f ≠ 0) :
    helicalWavelength f * f = CS9_Q := by
  unfold helicalWavelength
  field_simp [hf]

theorem angular_frequency_not_two_pi :
    angularFrequency 1 ≠ 2 * PI9_Q := by
  unfold angularFrequency THETA9_Q PI9_Q
  norm_num

theorem intensity_level_linear (I1 I2 I0 : ℚ) :
    intensityLevel (I1 + I2) I0 = intensityLevel I1 I0 + intensityLevel I2 I0 := by
  unfold intensityLevel
  ring

theorem stationary_doppler (f_src : ℚ) (k : ℤ) :
    binauralDoppler f_src 0 0 k = f_src * integerRadialFactor k := by
  unfold binauralDoppler CS9_Q
  simp

theorem exact_rest_energy (m : ℚ) :
    restEnergy m = 81 * m := by
  unfold restEnergy C9_Q
  ring

theorem kinetic_energy_k0 (m v : ℚ) :
    kineticEnergy m v 0 = (1 / 2 : ℚ) * m * (v * v) := by
  unfold kineticEnergy integerRadialFactor
  simp

theorem period_times_frequency (f : ℚ) (hf : f ≠ 0) :
    helicalPeriod f * f = 1 := by
  unfold helicalPeriod
  field_simp [hf]

theorem potential_energy_zero_height (m g : ℚ) :
    potentialEnergy m g 0 = 0 := by
  unfold potentialEnergy
  ring

theorem wavelength_at_cs9 :
    helicalWavelength CS9_Q = 1 := by
  unfold helicalWavelength CS9_Q
  norm_num

end CanonBase9.Physics

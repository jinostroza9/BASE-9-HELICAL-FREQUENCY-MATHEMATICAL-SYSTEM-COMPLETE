import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.WavePhysics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def CS9_Q : ℚ := 342
def C9_Q : ℚ := 9

def helicalWavelength (f : ℚ) : ℚ :=
  CS9_Q / f

def helicalPeriod (f : ℚ) : ℚ :=
  1 / f

def angularFrequency (f : ℚ) : ℚ :=
  THETA9_Q * f

def wavenumber (f : ℚ) : ℚ :=
  THETA9_Q / helicalWavelength f

def acousticImpedance (density : ℚ) : ℚ :=
  density * CS9_Q

def wavePower (impedance omega amplitude : ℚ) : ℚ :=
  (1 / 2 : ℚ) * impedance * (omega ^ 2) * (amplitude ^ 2)

def helicalHarmonic (n : ℚ) (k : ℤ) : ℚ :=
  n * F0_Q * (PHI9_Q ^ k)

def waveDoppler (f_src v_obs v_src : ℚ) (k : ℤ) : ℚ :=
  f_src * ((CS9_Q + v_obs) / (CS9_Q + v_src)) * (PHI9_Q ^ k)

theorem wave_speed_coherence (f : ℚ) (hf : f ≠ 0) :
    angularFrequency f / wavenumber f = CS9_Q := by
  unfold angularFrequency wavenumber helicalWavelength THETA9_Q CS9_Q
  field_simp [hf]

theorem lambda_times_frequency (f : ℚ) (hf : f ≠ 0) :
    helicalWavelength f * f = CS9_Q := by
  unfold helicalWavelength
  field_simp [hf]

theorem period_times_frequency (f : ℚ) (hf : f ≠ 0) :
    helicalPeriod f * f = 1 := by
  unfold helicalPeriod
  field_simp [hf]

theorem fundamental_harmonic_k0 :
    helicalHarmonic 1 0 = 81 / 2 := by
  unfold helicalHarmonic F0_Q
  simp

theorem doppler_no_shift (f_src : ℚ) (k : ℤ) :
    waveDoppler f_src 0 0 k = f_src * (PHI9_Q ^ k) := by
  unfold waveDoppler CS9_Q
  simp

theorem unit_impedance :
    acousticImpedance 1 = CS9_Q := by
  unfold acousticImpedance
  ring

end CanonBase9.WavePhysics
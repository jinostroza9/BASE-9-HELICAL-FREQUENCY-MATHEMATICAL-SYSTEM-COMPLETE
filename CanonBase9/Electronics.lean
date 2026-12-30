import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`Electronics` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Consolidated canonical constants: E9_ELEC, V_T_9, PHI9_Q, PI9_Q.
- Core relations: Ohm's law, power, voltage divider, amplifiers.
- LC resonance, quality factor, cutoff frequency, RC/RL impedances, RMS.
- Everything in `ℚ` and `ℤ`, without floats or real functions.
-/

namespace CanonBase9.Electronics

def E9_ELEC : ℚ := 9
def V_T_9 : ℚ := 26 / 1000
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def ohmsLawVoltage (I R : ℚ) : ℚ :=
  I * R

def powerVI (V I : ℚ) : ℚ :=
  V * I

def voltageDivider (V_in R1 R2 : ℚ) : ℚ :=
  V_in * R2 / (R1 + R2)

def invertingAmplifier (R_in R_f : ℚ) : ℚ :=
  -R_f / R_in

def nonInvertingAmplifier (R_in R_f : ℚ) : ℚ :=
  1 + R_f / R_in

def lcResonanceSquared (L C : ℚ) : ℚ :=
  1 / (L * C)

def qualityFactorSquared (R L C : ℚ) : ℚ :=
  L / ((R ^ 2) * C)

def cutoffFrequency9 (f_c : ℚ) (k : ℤ) : ℚ :=
  f_c * (PHI9_Q ^ k)

def rcImpedance (R C omega : ℚ) : ℚ × ℚ :=
  (R, -1 / (omega * C))

def rlImpedance (R L omega : ℚ) : ℚ × ℚ :=
  (R, omega * L)

def rmsSquared (V_peak : ℚ) : ℚ :=
  (V_peak ^ 2) / 2

def peakFromRmsSquared (V_rms : ℚ) : ℚ :=
  2 * (V_rms ^ 2)

theorem ohm_power_relation (I R : ℚ) :
    powerVI (ohmsLawVoltage I R) I = (I ^ 2) * R := by
  unfold powerVI ohmsLawVoltage
  ring

theorem non_inverting_plus_inverting (R_in R_f : ℚ) (h : R_in ≠ 0) :
    nonInvertingAmplifier R_in R_f + invertingAmplifier R_in R_f = 1 := by
  unfold nonInvertingAmplifier invertingAmplifier
  field_simp [h]
  ring

theorem rms_peak_inverse_example :
    peakFromRmsSquared 1 = 2 := by
  unfold peakFromRmsSquared
  norm_num

theorem lc_resonance_squared_example :
    lcResonanceSquared 2 (1 / 2) = 1 := by
  unfold lcResonanceSquared
  norm_num

theorem voltage_divider_half (V_in R : ℚ) (hR : R ≠ 0) :
    voltageDivider V_in R R = V_in / 2 := by
  unfold voltageDivider
  have h2R : R + R ≠ 0 := by
    intro hsum
    apply hR
    linarith
  field_simp [hR, h2R]
  ring

theorem cutoff_frequency_k0 (f_c : ℚ) :
    cutoffFrequency9 f_c 0 = f_c := by
  unfold cutoffFrequency9
  simp

theorem rms_squared_at_peak_two :
    rmsSquared 2 = 2 := by
  unfold rmsSquared
  norm_num

end CanonBase9.Electronics
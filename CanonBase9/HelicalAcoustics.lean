import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Module `HelicalAcoustics` of the Canon Base 9 framework in exact arithmetic over `ℚ` and `ℕ`.
Formalizes the rational operators and verifiable theorems of
`Treatise on Helical Acoustics Base 9 v4.0.pdf`, correcting the confusion between
`342₁₀` and `420₉` and avoiding `float`, `sqrt`, `log`, and fractional exponents.
-/

namespace CanonBase9.HelicalAcoustics

-- ============================================================
-- 1. CANONICAL CONSTANTS (CANONICAL LAYER IN ℚ)
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def CS9_Q : ℚ := 342          -- 342₁₀ = 420₉ = 4*81 + 2*9 + 0
def F_CLOCK_9 : ℚ := 54       -- 54₁₀ = 60₉
def F_SAMPLE_9 : ℚ := 486     -- 54 * 9 = 486 Hz
def SABINE_K : ℚ := 161 / 1000
def OPTIMAL_VOLUME_9 : ℚ := 729  -- 9^3

-- ============================================================
-- 2. RATIONAL ACOUSTIC OPERATORS
-- ============================================================

def acousticImpedance9 (rho9 : ℚ) : ℚ :=
  rho9 * CS9_Q

def acousticIntensity9 (p9 rho9 : ℚ) : ℚ :=
  (p9 ^ 2) / (2 * rho9 * CS9_Q)

def acousticPower9 (I9 A9 : ℚ) : ℚ :=
  I9 * A9

def acousticWavelength9 (f9 : ℚ) : ℚ :=
  CS9_Q / f9

def absorptionCoeff9 (Iabs Iinc : ℚ) : ℚ :=
  Iabs / Iinc

def reverberationTime9 (V9 A9 : ℚ) : ℚ :=
  (SABINE_K * V9) / A9

def bufferLatency9 (B9 fs9 : ℚ) : ℚ :=
  B9 / fs9

def binauralFrequency9 (fLeft fRight : ℚ) : ℚ :=
  fRight - fLeft

def rationalBinauralDoppler9 (fSrc vObs vSrc : ℚ) : ℚ :=
  fSrc * ((CS9_Q + vObs) / (CS9_Q + vSrc))

-- ============================================================
-- 3. VERIFIED THEOREMS
-- ============================================================

theorem coherent_acoustics_constants :
    PI9_Q = PHI9_Q ^ 2 ∧
    (4 : ℚ) * 81 + 2 * 9 = CS9_Q ∧
    CS9_Q / 9 = 38 ∧
    F_CLOCK_9 * 9 = F_SAMPLE_9 ∧
    (9 : ℚ) ^ 3 = OPTIMAL_VOLUME_9 := by
  unfold PI9_Q PHI9_Q CS9_Q F_CLOCK_9 F_SAMPLE_9 OPTIMAL_VOLUME_9
  norm_num

/-- Exact correction of λ₉ = 342 / f₉ for the E scale (40.5, 81, 162, 324, 648, 1296). -/
theorem wavelength_e_scale :
    acousticWavelength9 (81 / 2) = 76 / 9 ∧
    acousticWavelength9 81 = 38 / 9 ∧
    acousticWavelength9 162 = 19 / 9 ∧
    acousticWavelength9 324 = 19 / 18 ∧
    acousticWavelength9 648 = 19 / 36 ∧
    acousticWavelength9 1296 = 19 / 72 := by
  unfold acousticWavelength9 CS9_Q
  norm_num

/-- Acoustic impedance of air (ρ₉ = 1) equal to c_{s,9} = 342 (420₉). -/
theorem exact_air_impedance :
    acousticImpedance9 1 = 342 := by
  unfold acousticImpedance9 CS9_Q
  norm_num

/-- Exact 1-second latency for buffer B₉ = 486 and f_{s,9} = 486 Hz. -/
theorem buffer_latency_one_second :
    bufferLatency9 F_SAMPLE_9 F_SAMPLE_9 = 1 := by
  unfold bufferLatency9 F_SAMPLE_9
  norm_num

/-- Canonical binaural frequencies from Table 7.3. -/
theorem canonical_binaurals :
    binauralFrequency9 54 54 = 0 ∧
    binauralFrequency9 54 81 = 27 ∧
    binauralFrequency9 54 108 = 54 ∧
    binauralFrequency9 54 162 = 108 ∧
    binauralFrequency9 81 162 = 81 ∧
    binauralFrequency9 162 324 = 162 ∧
    binauralFrequency9 324 648 = 324 := by
  unfold binauralFrequency9
  norm_num

/-- At relative rest (v_obs = v_src), rational Doppler preserves the source frequency. -/
theorem doppler_rest_identity (fSrc v : ℚ) (h : CS9_Q + v ≠ 0) :
    rationalBinauralDoppler9 fSrc v v = fSrc := by
  unfold rationalBinauralDoppler9
  field_simp [h]

-- ============================================================
-- 4. EXTENSION: ARCHITECTURE, DIGITAL, CODEC AND RHYTHMS
-- ============================================================

-- Acoustic materials (exact absorption coefficient α₉)
inductive AcousticMaterial where
  | Concrete | Brick | Wood | Plaster | Fiberglass | AcousticFoam
  deriving DecidableEq, Repr

def alphaMaterial9 : AcousticMaterial → ℚ
  | .Concrete     => 1 / 81
  | .Brick        => 1 / 27
  | .Wood         => 1 / 9
  | .Plaster      => 1 / 9
  | .Fiberglass   => 1 / 3
  | .AcousticFoam => 8 / 9

-- Optimal helical room proportions 1 : φ₉ : φ₉²
def roomProportionLength : ℚ := 1
def roomProportionWidth  : ℚ := PHI9_Q
def roomProportionHeight : ℚ := PI9_Q

-- Linear formula for speed of sound as a function of T (°C): 331 + (3/5)*T
def linearSoundSpeed (T : ℚ) : ℚ :=
  331 + (3 / 5) * T

-- Base-9 digital quantization: (Amax - Amin) / 9^n
def quantization9 (Amax Amin : ℚ) (n : ℕ) : ℚ :=
  (Amax - Amin) / (9 ^ n)

-- Maximum admissible frequency by helical Nyquist (fs / 2)
def nyquistMax9 (fs : ℚ) : ℚ :=
  fs / 2

-- Total byte size of the helical codec (5 blocks of 9 bytes + 9*n data bytes)
def codecBytes9 (n : ℕ) : ℕ :=
  9 * 5 + 9 * n

-- Helical audio codecs (rate in Hz)
inductive AudioCodec9 where
  | PCM9 | FLAC9 | MP39 | AAC9 | Opus9
  deriving DecidableEq, Repr

def codecRate9 : AudioCodec9 → ℚ
  | .PCM9  => 486
  | .FLAC9 => 324
  | .MP39  => 162
  | .AAC9  => 216
  | .Opus9 => 108

-- Induced brain rhythms (binaural frequency in Hz)
inductive BrainRhythm9 where
  | Delta | Theta | Alpha | Beta | Gamma
  deriving DecidableEq, Repr

def rhythmFreq9 : BrainRhythm9 → ℚ
  | .Delta => 81 / 2
  | .Theta => 81
  | .Alpha => 243 / 2
  | .Beta  => 162
  | .Gamma => 243

-- Optimal reverberation times (T60,opt,9)
inductive VenueType9 where
  | Speech | ChamberMusic | Opera | Cathedral
  deriving DecidableEq, Repr

def t60Optimal9 : VenueType9 → ℚ
  | .Speech       => 1 / 9
  | .ChamberMusic => 1 / 3
  | .Opera        => 8 / 9
  | .Cathedral    => 1

-- ============================================================
-- 5. EXTENSION THEOREMS
-- ============================================================

theorem material_absorption_order :
    alphaMaterial9 .Concrete < alphaMaterial9 .Brick ∧
    alphaMaterial9 .Brick < alphaMaterial9 .Wood ∧
    alphaMaterial9 .Wood = alphaMaterial9 .Plaster ∧
    alphaMaterial9 .Plaster < alphaMaterial9 .Fiberglass ∧
    alphaMaterial9 .Fiberglass < alphaMaterial9 .AcousticFoam := by
  unfold alphaMaterial9
  norm_num

theorem helical_room_proportions :
    roomProportionLength = 1 ∧
    roomProportionWidth = 16 / 9 ∧
    roomProportionHeight = 256 / 81 ∧
    roomProportionWidth ^ 2 = roomProportionHeight := by
  unfold roomProportionLength roomProportionWidth roomProportionHeight PHI9_Q PI9_Q
  norm_num

theorem speed_t18_exact_approximation :
    linearSoundSpeed 18 = 1709 / 5 ∧
    CS9_Q - linearSoundSpeed 18 = 1 / 5 := by
  unfold linearSoundSpeed CS9_Q
  norm_num

theorem canonical_sampling_nyquist :
    nyquistMax9 F_SAMPLE_9 = 243 := by
  unfold nyquistMax9 F_SAMPLE_9
  norm_num

theorem codec_bytes_multiple_of_nine (n : ℕ) :
    codecBytes9 n = 9 * (5 + n) := by
  unfold codecBytes9
  ring

theorem nine_bit_quantization (Amax Amin : ℚ) :
    quantization9 Amax Amin 1 = (Amax - Amin) / 9 ∧
    quantization9 Amax Amin 2 = (Amax - Amin) / 81 := by
  unfold quantization9
  norm_num

theorem codecs_order_and_ratios :
    codecRate9 .PCM9 = 9 * 54 ∧
    codecRate9 .FLAC9 = (2 / 3) * codecRate9 .PCM9 ∧
    codecRate9 .MP39 = (1 / 3) * codecRate9 .PCM9 ∧
    codecRate9 .AAC9 = (4 / 9) * codecRate9 .PCM9 ∧
    codecRate9 .Opus9 = (2 / 9) * codecRate9 .PCM9 := by
  unfold codecRate9
  norm_num

theorem brain_rhythms_progression :
    rhythmFreq9 .Theta = 2 * rhythmFreq9 .Delta ∧
    rhythmFreq9 .Alpha = 3 * rhythmFreq9 .Delta ∧
    rhythmFreq9 .Beta  = 4 * rhythmFreq9 .Delta ∧
    rhythmFreq9 .Gamma = 6 * rhythmFreq9 .Delta := by
  unfold rhythmFreq9
  norm_num

theorem optimal_t60_strictly_increasing :
    t60Optimal9 .Speech < t60Optimal9 .ChamberMusic ∧
    t60Optimal9 .ChamberMusic < t60Optimal9 .Opera ∧
    t60Optimal9 .Opera < t60Optimal9 .Cathedral := by
  unfold t60Optimal9
  norm_num

end CanonBase9.HelicalAcoustics
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`HelicalPsychoacoustics` module of the Canon Base 9 framework in exact arithmetic over `ℚ` and `ℕ`.
Formalizes and corrects `TRATADO DE PSICOACÚSTICA HELICOIDAL BASE 9 v1.0.pdf` and integrates the
72-value frequency matrix (`FRECUENCIAS.pdf`) and its bridge with the 4 DNA bases.
-/

namespace CanonBase9.HelicalPsychoacoustics

-- ============================================================
-- 1. CANONICAL CONSTANTS (CANONICO LAYER IN ℚ)
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2            -- 40.5 = 81/2 Hz (carrier f_c)
def CS9_Q : ℚ := 342              -- 342₁₀ = 420₉ m/s
def VITRUVIO_L9 : ℚ := 648        -- 648₁₀ = 800₉ mm
def K_ORGANO_9 : ℚ := 26244       -- Exact invariant constant: 648 * (81/2) = 26244

-- ============================================================
-- 2. EXACT PSYCHOACOUSTIC OPERATORS
-- ============================================================

/-- Exact binary harmonic of the carrier: (81/2) * 2^n. -/
def carrierHarmonic (n : ℕ) : ℚ :=
  F0_Q * (2 ^ n)

/-- Exact organ frequency corrected from Vitruvius: f_s = 26244 / L (in mm). -/
def organFreqFromL (Lmm : ℚ) : ℚ :=
  K_ORGANO_9 / Lmm

/-- Therapeutic exposure duration in multiples of 9 seconds. -/
def exposureDuration (n : ℕ) : ℕ :=
  9 * n

-- Canonical modulation (in exact Hz in ℚ)
inductive ModulationRhythm9 where
  | Theta | Alpha | Beta | Gamma
  deriving DecidableEq, Repr

def modulationFreq9 : ModulationRhythm9 → ℚ
  | .Theta => 81
  | .Alpha => 243 / 2
  | .Beta  => 162
  | .Gamma => 243

-- The 20 organs of the treatise
inductive Organ9 where
  | Body | Heart | Lungs | Brain | Liver
  | Kidneys | Stomach | Intestines | Muscles | Blood
  | Eyes | Thyroid | Femur | Spine | Skull
  | Pituitary | Thymus | Adrenal | Pancreas | Uterus
  deriving DecidableEq, Repr

/-- Canonical length in mm (ℚ). -/
def organLengthMm : Organ9 → ℚ
  | .Body       => 648
  | .Heart      => 81
  | .Lungs      => 162
  | .Brain      => 108
  | .Liver      => 243 / 2
  | .Kidneys    => 54
  | .Stomach    => 81
  | .Intestines => 648
  | .Muscles    => 324
  | .Blood      => 405
  | .Eyes       => 27
  | .Thyroid    => 81 / 2
  | .Femur      => 405
  | .Spine      => 486
  | .Skull      => 162
  | .Pituitary  => 162 / 25      -- 6.48 = 648/100 = 162/25 mm
  | .Thymus     => 81
  | .Adrenal    => 27
  | .Pancreas   => 81
  | .Uterus     => 162

/-- Healing frequency f_s in Hz (ℚ). -/
def organHealingFreq : Organ9 → ℚ
  | .Body       => 81 / 2
  | .Heart      => 324
  | .Lungs      => 162
  | .Brain      => 243
  | .Liver      => 216
  | .Kidneys    => 486
  | .Stomach    => 324
  | .Intestines => 81 / 2
  | .Muscles    => 81
  | .Blood      => 324 / 5       -- 64.8 = 324/5 Hz
  | .Eyes       => 972
  | .Thyroid    => 648
  | .Femur      => 324 / 5
  | .Spine      => 54
  | .Skull      => 162
  | .Pituitary  => 4050
  | .Thymus     => 324
  | .Adrenal    => 972
  | .Pancreas   => 324
  | .Uterus     => 162

-- ============================================================
-- 3. VERIFIED THEOREMS
-- ============================================================

theorem coherent_psychoacoustics_constants :
    PI9_Q = PHI9_Q ^ 2 ∧
    VITRUVIO_L9 * F0_Q = K_ORGANO_9 ∧
    (4 : ℚ) * 81 + 2 * 9 = CS9_Q := by
  unfold PI9_Q PHI9_Q VITRUVIO_L9 F0_Q K_ORGANO_9 CS9_Q
  norm_num

/-- Actual binary harmonics of the carrier (correcting the jumps in table 3.2). -/
theorem exact_carrier_harmonics :
    carrierHarmonic 0 = 81 / 2 ∧
    carrierHarmonic 1 = 81 ∧
    carrierHarmonic 2 = 162 ∧
    carrierHarmonic 3 = 324 ∧
    carrierHarmonic 4 = 648 ∧
    carrierHarmonic 5 = 1296 := by
  unfold carrierHarmonic F0_Q
  norm_num

/-- Exact invariant f_s = 26244 / L_mm verified for all 20 organs of the treatise. -/
theorem all_organs_satisfy_invariant (o : Organ9) :
    organFreqFromL (organLengthMm o) = organHealingFreq o := by
  cases o <;> unfold organFreqFromL organLengthMm organHealingFreq K_ORGANO_9 <;> norm_num

/-- Exact progression of modulation frequencies with respect to f₀ = 81/2. -/
theorem modulations_multiples_of_f0 :
    modulationFreq9 .Theta = 2 * F0_Q ∧
    modulationFreq9 .Alpha = 3 * F0_Q ∧
    modulationFreq9 .Beta  = 4 * F0_Q ∧
    modulationFreq9 .Gamma = 6 * F0_Q := by
  unfold modulationFreq9 F0_Q
  norm_num

/-- Canonical therapeutic sessions in exact multiples of 9 seconds. -/
theorem canonical_durations :
    exposureDuration 1 = 9 ∧
    exposureDuration 2 = 18 ∧
    exposureDuration 3 = 27 ∧
    exposureDuration 4 = 36 ∧
    exposureDuration 6 = 54 ∧
    exposureDuration 9 = 81 := by
  unfold exposureDuration
  norm_num

-- ============================================================
-- 4. EXTENSION: FREQUENCY MATRIX (72) AND DNA BRIDGE
-- ============================================================

def N_OCTAVES_9 : ℕ := 6
def N_NOTES_9 : ℕ := 12

def sequenceA9 : ℕ → ℚ
  | 0  => 0
  | 1  => 4
  | 2  => 9
  | 3  => 14
  | 4  => 19
  | 5  => 24
  | 6  => 30
  | 7  => 36
  | 8  => 42
  | 9  => 49
  | 10 => 56
  | 11 => 64
  | _  => 0

def canonicalFrequency9 (n m : ℕ) : ℚ :=
  9 * (72 + sequenceA9 n) * (2 ^ m) / 16

def frequencyE9 (m : ℕ) : ℚ :=
  canonicalFrequency9 0 m

def shiftedFrequency9 (n m : ℕ) (k : ℤ) : ℚ :=
  canonicalFrequency9 n m * ((2 : ℚ) ^ k)

-- Exact frequencies of nitrogenous bases (ℚ)
def dnaBaseFreq9 : ℕ → ℚ
  | 0 => 81 / 2   -- A
  | 1 => 81       -- T
  | 2 => 162      -- G
  | 3 => 324      -- C
  | _ => 0

theorem frequency_matrix_72_and_e :
    N_OCTAVES_9 * N_NOTES_9 = 72 ∧
    canonicalFrequency9 0 0 = F0_Q ∧
    frequencyE9 1 = 81 ∧
    frequencyE9 2 = 162 ∧
    frequencyE9 3 = 324 := by
  simp [N_OCTAVES_9, N_NOTES_9, frequencyE9, canonicalFrequency9, sequenceA9, F0_Q]
  norm_num

theorem zero_shift_identity9 (n m : ℕ) :
    shiftedFrequency9 n m 0 = canonicalFrequency9 n m := by
  unfold shiftedFrequency9
  simp

theorem dna_bases_e_matrix_bridge :
    dnaBaseFreq9 0 = frequencyE9 0 ∧
    dnaBaseFreq9 1 = frequencyE9 1 ∧
    dnaBaseFreq9 2 = frequencyE9 2 ∧
    dnaBaseFreq9 3 = frequencyE9 3 := by
  simp [dnaBaseFreq9, frequencyE9, canonicalFrequency9, sequenceA9]
  norm_num

end CanonBase9.HelicalPsychoacoustics

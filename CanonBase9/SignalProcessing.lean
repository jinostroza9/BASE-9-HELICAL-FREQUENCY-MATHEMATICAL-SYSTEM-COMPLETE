import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `SignalProcessing` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Canonical constants: PI9_Q, PHI9_Q, TWO_PI9_Q.
- Scalar helical scaling and its properties.
- Scalar signal power and its properties.
- Scalar Hann window and its cases.
- Scalar band-pass filter and its properties.
- Relations between canonical constants and order bounds.
- Everything in ℚ, without floats, without `sqrt`, without real `sin`/`cos`.
-/

namespace CanonBase9.SignalProcessing

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def PI9_Q : ℚ := 256 / 81
def PHI9_Q : ℚ := 16 / 9
def TWO_PI9_Q : ℚ := 2 * PI9_Q

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def scalarHelicalScale (x factor : ℚ) : ℚ :=
  x * factor

def scalarSignalPower (x : ℚ) : ℚ :=
  x ^ 2

def scalarHannWindowStep (c : ℚ) : ℚ :=
  (1 / 2) * (1 - c)

def scalarBandPassFilter (low high : ℚ) : ℚ :=
  high - low

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem two_pi9_value :
    TWO_PI9_Q = 512 / 81 := by
  unfold TWO_PI9_Q PI9_Q
  norm_num

theorem scale_identity (x : ℚ) :
    scalarHelicalScale x 1 = x := by
  unfold scalarHelicalScale
  ring

theorem band_pass_symmetric_zero (f : ℚ) :
    scalarBandPassFilter f f = 0 := by
  unfold scalarBandPassFilter
  ring

theorem power_at_zero :
    scalarSignalPower 0 = 0 := by
  unfold scalarSignalPower
  ring

-- ============================================================
-- 4. EXTENSIONS: HELICAL SCALING
-- ============================================================

theorem scale_zero (x : ℚ) :
    scalarHelicalScale x 0 = 0 := by
  unfold scalarHelicalScale
  ring

theorem scale_composition (x a b : ℚ) :
    scalarHelicalScale x (a * b) =
      scalarHelicalScale (scalarHelicalScale x a) b := by
  unfold scalarHelicalScale
  ring

theorem scale_phi9 (x : ℚ) :
    scalarHelicalScale x PHI9_Q = x * (16 / 9) := by
  unfold scalarHelicalScale PHI9_Q
  ring

theorem scale_pi9 (x : ℚ) :
    scalarHelicalScale x PI9_Q = x * (256 / 81) := by
  unfold scalarHelicalScale PI9_Q
  ring

-- ============================================================
-- 5. EXTENSIONS: SIGNAL POWER
-- ============================================================

theorem power_one :
    scalarSignalPower 1 = 1 := by
  unfold scalarSignalPower
  norm_num

theorem power_minus_one :
    scalarSignalPower (-1) = 1 := by
  unfold scalarSignalPower
  norm_num

theorem power_symmetric (x : ℚ) :
    scalarSignalPower x = scalarSignalPower (-x) := by
  unfold scalarSignalPower
  ring

theorem power_nonneg (x : ℚ) :
    0 ≤ scalarSignalPower x := by
  unfold scalarSignalPower
  exact sq_nonneg x

theorem power_product (x y : ℚ) :
    scalarSignalPower (x * y) =
      scalarSignalPower x * scalarSignalPower y := by
  unfold scalarSignalPower
  ring

-- ============================================================
-- 6. EXTENSIONS: SCALAR HANN WINDOW
-- ============================================================

theorem window_at_one :
    scalarHannWindowStep 1 = 0 := by
  unfold scalarHannWindowStep
  norm_num

theorem window_at_minus_one :
    scalarHannWindowStep (-1) = 1 := by
  unfold scalarHannWindowStep
  norm_num

theorem window_at_zero :
    scalarHannWindowStep 0 = 1 / 2 := by
  unfold scalarHannWindowStep
  norm_num

-- ============================================================
-- 7. EXTENSIONS: BAND-PASS FILTER
-- ============================================================

theorem band_pass_zero_low (high : ℚ) :
    scalarBandPassFilter 0 high = high := by
  unfold scalarBandPassFilter
  ring

theorem band_pass_zero_high (low : ℚ) :
    scalarBandPassFilter low 0 = -low := by
  unfold scalarBandPassFilter
  ring

theorem band_pass_antisymmetric (low high : ℚ) :
    scalarBandPassFilter low high =
      -scalarBandPassFilter high low := by
  unfold scalarBandPassFilter
  ring

theorem band_pass_shift (low d : ℚ) :
    scalarBandPassFilter low (low + d) = d := by
  unfold scalarBandPassFilter
  ring

-- ============================================================
-- 8. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem two_pi9_is_two_phi9_squared :
    TWO_PI9_Q = 2 * PHI9_Q ^ 2 := by
  unfold TWO_PI9_Q PI9_Q PHI9_Q
  norm_num

-- ============================================================
-- 9. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem PI9_pos : 0 < PI9_Q := by
  unfold PI9_Q
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem TWO_PI9_pos : 0 < TWO_PI9_Q := by
  unfold TWO_PI9_Q PI9_Q
  norm_num

theorem PI9_gt_three : 3 < PI9_Q := by
  unfold PI9_Q
  norm_num

end CanonBase9.SignalProcessing

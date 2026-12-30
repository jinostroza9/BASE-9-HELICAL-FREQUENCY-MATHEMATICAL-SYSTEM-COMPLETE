import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.CodecAudio

def FS_CANON_9_Q : ℚ := 46656
def N_BLOCK_9_Q : ℚ := 729
def N_WINDOW_9_Q : ℚ := 1458
def N_BARS_9_Q : ℚ := 9
def Q_LEVEL_9_Q : ℚ := 9
def F0_Q : ℚ := 81 / 2
def PHI9_Q : ℚ := 16 / 9

def N_BLOCK_9 : ℤ := 729
def N_WINDOW_9 : ℤ := 1458
def N_BARS_9 : ℤ := 9

def barkBarFrequency9 (i : Nat) : ℚ :=
  F0_Q * (PHI9_Q ^ i)

def quantizationMatrixStep9 (level i j : Nat) : ℚ :=
  (PHI9_Q ^ level) * ((i + 1 : ℚ) / (j + 1 : ℚ))

def hearingThresholdBase9 (k : Nat) : ℚ :=
  (PHI9_Q ^ k)⁻¹ * (1 / 9)

theorem window_is_double_block :
    N_WINDOW_9 = 2 * N_BLOCK_9 := by
  unfold N_WINDOW_9 N_BLOCK_9
  norm_num

theorem block9_is_nine_cubed :
    N_BLOCK_9_Q = 9 ^ 3 := by
  unfold N_BLOCK_9_Q
  norm_num

theorem bark_bar_zero_is_f0 :
    barkBarFrequency9 0 = F0_Q := by
  unfold barkBarFrequency9
  simp

theorem quantization_step_diagonal (level i : Nat) (hi : (i : ℚ) + 1 ≠ 0) :
    quantizationMatrixStep9 level i i = PHI9_Q ^ level := by
  unfold quantizationMatrixStep9
  field_simp [hi]

theorem window_q_is_double_block_q :
    N_WINDOW_9_Q = 2 * N_BLOCK_9_Q := by
  unfold N_WINDOW_9_Q N_BLOCK_9_Q
  norm_num

theorem hearing_threshold_base9_zero :
    hearingThresholdBase9 0 = 1 / 9 := by
  unfold hearingThresholdBase9
  simp

end CanonBase9.CodecAudio

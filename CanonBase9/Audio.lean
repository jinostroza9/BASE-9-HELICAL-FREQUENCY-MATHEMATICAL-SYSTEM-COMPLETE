import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Audio

def F_REFRESH_9_Q : ℚ := 54
def BUFFER_9_Q : ℚ := 486
def FS_CANON_9_Q : ℚ := 46656
def F0_Q : ℚ := 81 / 2
def F_MIN_9_Q : ℚ := 81 / 4
def F_MAX_9_Q : ℚ := 20736
def CS9_Q : ℚ := 342
def D_EARS_9_Q : ℚ := 9

def BITS_9 : ℤ := 18
def CHANNELS_9 : ℤ := 9

def aN (n : Nat) : ℚ :=
  match n with
  | 0 => 0
  | 1 => 4
  | 2 => 9
  | 3 => 14
  | 4 => 19
  | 5 => 24
  | 6 => 30
  | 7 => 36
  | 8 => 42
  | 9 => 49
  | 10 => 56
  | 11 => 64
  | _ => 0

def exactFrequency (n m : Nat) : ℚ :=
  9 * (72 + aN n) * (2 ^ m) / 16

def helicalITD (sinTheta : ℚ) : ℚ :=
  D_EARS_9_Q * sinTheta / CS9_Q

theorem buffer9_is_nine_times_refresh :
    BUFFER_9_Q = 9 * F_REFRESH_9_Q := by
  unfold BUFFER_9_Q F_REFRESH_9_Q
  norm_num

theorem fs_canon9_factorization :
    FS_CANON_9_Q = (9 ^ 3) * (2 ^ 6) := by
  unfold FS_CANON_9_Q
  norm_num

theorem exact_audio_spiral_range :
    F_MIN_9_Q = F0_Q / 2 ∧ F_MAX_9_Q = F0_Q * 512 := by
  unfold F_MIN_9_Q F_MAX_9_Q F0_Q
  norm_num

theorem base_frequency_n0_m0 :
    exactFrequency 0 0 = 81 / 2 := by
  unfold exactFrequency aN
  norm_num

theorem itd_at_zero (sinTheta : ℚ) (h : sinTheta = 0) :
    helicalITD sinTheta = 0 := by
  unfold helicalITD D_EARS_9_Q CS9_Q
  rw [h]
  norm_num

theorem itd_at_unity :
    helicalITD 1 = 9 / 342 := by
  unfold helicalITD D_EARS_9_Q CS9_Q
  norm_num

theorem buffer9_power_of_nine :
    BUFFER_9_Q = (9 ^ 3) * (2 / 3) := by
  unfold BUFFER_9_Q
  norm_num

end CanonBase9.Audio

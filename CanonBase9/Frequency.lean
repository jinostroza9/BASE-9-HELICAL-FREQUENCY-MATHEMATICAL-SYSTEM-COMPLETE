import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Frequency

def F0_Q : ℚ := 81 / 2
def F_CLOCK_9 : ℚ := 54
def FS_9 : ℚ := 486
def N_OCTAVES : Nat := 6
def N_NOTES : Nat := 12

def sequenceA : Nat -> ℚ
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

def canonicalFrequency (n m : Nat) : ℚ :=
  9 * (72 + sequenceA n) * ((2 : ℚ) ^ m) / 16

def eFrequency (m : Nat) : ℚ :=
  canonicalFrequency 0 m

def shiftedFrequency (n m : Nat) (k : ℤ) : ℚ :=
  canonicalFrequency n m * ((2 : ℚ) ^ k)

theorem f0_note_e_octave_zero :
    canonicalFrequency 0 0 = F0_Q := by
  unfold canonicalFrequency sequenceA F0_Q
  norm_num

theorem sampling_is_nine_times_clock :
    FS_9 = 9 * F_CLOCK_9 := by
  unfold FS_9 F_CLOCK_9
  norm_num

theorem total_matrix_72_values :
    N_OCTAVES * N_NOTES = 72 := by
  unfold N_OCTAVES N_NOTES
  norm_num

theorem e_octave_one_is_81 :
    eFrequency 1 = 81 := by
  unfold eFrequency canonicalFrequency sequenceA
  norm_num

theorem zero_shift_identity (n m : Nat) :
    shiftedFrequency n m (0 : ℤ) = canonicalFrequency n m := by
  unfold shiftedFrequency
  simp

end CanonBase9.Frequency

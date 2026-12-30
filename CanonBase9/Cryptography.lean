import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Cryptography

def MODULO_9 : ℤ := 9
def MAX_ROOT_9 : ℤ := 8
def PUBLIC_E_9 : ℤ := 3
def P9_MODULO : ℤ := 19683

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def angularShift (angle : ℤ) : ℤ :=
  (angle / 36) % MODULO_9

def caesarEncryptIdx (idx shift : ℤ) : ℤ :=
  (idx + shift) % MODULO_9

def caesarDecryptIdx (idx shift : ℤ) : ℤ :=
  (idx - shift) % MODULO_9

def dh9Encrypt (g a p : ℤ) : ℤ :=
  (g ^ a.toNat) % p

def dh9Shared (otherA b p : ℤ) : ℤ :=
  (otherA ^ b.toNat) % p

def digitalRoot9 (n : ℤ) : ℤ :=
  n % MAX_ROOT_9

def phi9HashScale (ordSum : ℚ) : ℚ :=
  (ordSum * PHI9_Q) * 9

theorem p9_is_three_to_the_ninth :
    P9_MODULO = (3 : ℤ) ^ 9 := by
  unfold P9_MODULO
  norm_num

theorem angle_288_gives_8_steps :
    angularShift 288 = 8 := by
  unfold angularShift MODULO_9
  norm_num

theorem angle_324_closes_cycle :
    angularShift 324 = 0 := by
  unfold angularShift MODULO_9
  norm_num

theorem caesar_roundtrip_idx :
    caesarDecryptIdx (caesarEncryptIdx 4 7) 7 = 4 := by
  unfold caesarDecryptIdx caesarEncryptIdx MODULO_9
  norm_num

theorem dh9_keys_match_example :
    dh9Shared (dh9Encrypt 9 3 19683) 5 19683 =
      dh9Shared (dh9Encrypt 9 5 19683) 3 19683 := by
  unfold dh9Shared dh9Encrypt
  norm_num

theorem digital_root_9_of_nine :
    digitalRoot9 9 = 1 := by
  unfold digitalRoot9 MAX_ROOT_9
  norm_num

theorem digital_root_9_of_eight :
    digitalRoot9 8 = 0 := by
  unfold digitalRoot9 MAX_ROOT_9
  norm_num

theorem phi9_hash_unit_scale :
    phi9HashScale 1 = 16 := by
  unfold phi9HashScale PHI9_Q
  norm_num

end CanonBase9.Cryptography
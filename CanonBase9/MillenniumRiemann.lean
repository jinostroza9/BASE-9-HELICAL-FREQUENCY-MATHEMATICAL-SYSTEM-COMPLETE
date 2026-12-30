import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumRiemann

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def CRIT_BASE_Q : ℚ := 81 / 4
def ZETA_BASE_Q : ℚ := 81 / 2

def criticalFreqK (k : Nat) : ℚ :=
  CRIT_BASE_Q * (PHI9_Q ^ k)

def zeroFreqK1 (t9 : ℚ) : ℚ :=
  ZETA_BASE_Q * t9 * PHI9_Q

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem critical_frequency_k1_is_u9 :
    criticalFreqK 1 = 36 ∧ criticalFreqK 1 = U9_Q := by
  unfold criticalFreqK CRIT_BASE_Q PHI9_Q U9_Q
  norm_num

theorem critical_frequency_connections :
    criticalFreqK 1 * 9 = THETA9_Q ∧
    criticalFreqK 1 * 2 = 72 := by
  unfold criticalFreqK CRIT_BASE_Q PHI9_Q THETA9_Q
  norm_num

theorem first_zeros_k1 :
    zeroFreqK1 1 = 72 ∧
    zeroFreqK1 2 = 144 ∧
    zeroFreqK1 3 = 216 ∧
    zeroFreqK1 4 = 288 := by
  unfold zeroFreqK1 ZETA_BASE_Q PHI9_Q
  norm_num

theorem multiple_of_u9_in_zero (t9 : ℤ) :
    ∃ m : ℤ, zeroFreqK1 (t9 : ℚ) = U9_Q * (m : ℚ) := by
  refine ⟨2 * t9, ?_⟩
  unfold zeroFreqK1 ZETA_BASE_Q PHI9_Q U9_Q
  push_cast
  ring

end CanonBase9.MillenniumRiemann
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumYangMills

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def BASE_FREQ_Q : ℚ := 81 / 2

def massGapK (k : Nat) : ℚ :=
  BASE_FREQ_Q * (PHI9_Q ^ k)

def stringTensionK (k : Nat) : ℚ :=
  9 * (PHI9_Q ^ k)

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem mass_gap_k1_is_72_and_positive :
    massGapK 1 = 72 ∧ 0 < massGapK 1 := by
  unfold massGapK BASE_FREQ_Q PHI9_Q
  norm_num

theorem mass_gap_k1_connections :
    massGapK 1 = 2 * U9_Q ∧
    massGapK 1 * 9 = 648 ∧
    massGapK 1 * (9 / 2) = THETA9_Q := by
  unfold massGapK BASE_FREQ_Q PHI9_Q U9_Q THETA9_Q
  norm_num

theorem string_tension_k1_is_16 :
    stringTensionK 1 = 16 := by
  unfold stringTensionK PHI9_Q
  norm_num

theorem multiple_of_u9_in_gap (m : ℤ) :
    ∃ k_u9 : ℤ, massGapK 1 * (m : ℚ) = U9_Q * (k_u9 : ℚ) := by
  refine ⟨2 * m, ?_⟩
  have h72 : massGapK 1 = 72 := by
    unfold massGapK BASE_FREQ_Q PHI9_Q
    norm_num
  rw [h72]
  unfold U9_Q
  push_cast
  ring

end CanonBase9.MillenniumYangMills
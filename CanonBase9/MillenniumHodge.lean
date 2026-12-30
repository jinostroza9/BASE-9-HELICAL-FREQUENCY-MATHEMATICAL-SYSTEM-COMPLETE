import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumHodge

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def BASE_FREQ_Q : ℚ := 81 / 2
def U9_Q : ℚ := 36

def hodgeFreqK (p q : ℚ) (k : Nat) : ℚ :=
  BASE_FREQ_Q * (p + q) * (PHI9_Q ^ k)

def hodgeFreqK1 (p q : ℚ) : ℚ :=
  72 * (p + q)

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem equivalence_hodge_freq_k1 (p q : ℚ) :
    hodgeFreqK p q 1 = hodgeFreqK1 p q := by
  unfold hodgeFreqK hodgeFreqK1 BASE_FREQ_Q PHI9_Q
  ring

theorem pp_classes_k1_table :
    hodgeFreqK 1 1 1 = 144 ∧
    hodgeFreqK 2 2 1 = 288 ∧
    hodgeFreqK 3 3 1 = 432 ∧
    hodgeFreqK 4 4 1 = 576 ∧
    hodgeFreqK 5 5 1 = 720 := by
  unfold hodgeFreqK BASE_FREQ_Q PHI9_Q
  norm_num

theorem multiple_of_u9_in_pp_class (m : ℤ) :
    ∃ k_u9 : ℤ, hodgeFreqK1 (m : ℚ) (m : ℚ) = U9_Q * (k_u9 : ℚ) := by
  refine ⟨4 * m, ?_⟩
  unfold hodgeFreqK1 U9_Q
  push_cast
  ring

end CanonBase9.MillenniumHodge

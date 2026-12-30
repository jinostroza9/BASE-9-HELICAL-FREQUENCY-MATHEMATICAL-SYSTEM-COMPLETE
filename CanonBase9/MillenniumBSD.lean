import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumBSD

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def BASE_FREQ_Q : ℚ := 81 / 2
def U9_Q : ℚ := 36

def freqRankK1 (r9 : ℚ) : ℚ :=
  BASE_FREQ_Q * r9 * PHI9_Q

def directRankFreq (r9 : ℚ) : ℚ :=
  72 * r9

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem equivalence_freq_k1_and_72r (r9 : ℚ) :
    freqRankK1 r9 = directRankFreq r9 := by
  unfold freqRankK1 directRankFreq BASE_FREQ_Q PHI9_Q
  ring

theorem rank_table_0_to_6 :
    freqRankK1 0 = 0 ∧
    freqRankK1 1 = 72 ∧
    freqRankK1 2 = 144 ∧
    freqRankK1 3 = 216 ∧
    freqRankK1 4 = 288 ∧
    freqRankK1 5 = 360 ∧
    freqRankK1 6 = 432 := by
  unfold freqRankK1 BASE_FREQ_Q PHI9_Q
  norm_num

theorem multiple_of_u9_in_rank (r9 : ℤ) :
    ∃ m : ℤ, directRankFreq (r9 : ℚ) = U9_Q * (m : ℚ) := by
  refine ⟨2 * r9, ?_⟩
  unfold directRankFreq U9_Q
  push_cast
  ring

end CanonBase9.MillenniumBSD

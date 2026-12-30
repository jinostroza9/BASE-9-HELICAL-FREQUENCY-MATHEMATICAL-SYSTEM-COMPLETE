import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumPvsNP

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def BASE_FREQ_Q : ℚ := 81 / 2
def N_STAR_Q : ℚ := 6561
def BOUNDARY_FREQ_Q : ℚ := 472392

def sizeFreqK1 (n9 : ℚ) : ℚ :=
  BASE_FREQ_Q * n9 * PHI9_Q

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem n_star_boundary_identities :
    N_STAR_Q = ((9 : ℚ) ^ 4) ∧
    N_STAR_Q = ((81 : ℚ) ^ 2) ∧
    N_STAR_Q = ((3 : ℚ) ^ 8) ∧
    ((9 : ℚ) ^ 4) ≠ 243 := by
  unfold N_STAR_Q
  norm_num

theorem boundary_frequency_k1 :
    sizeFreqK1 N_STAR_Q = BOUNDARY_FREQ_Q ∧
    BOUNDARY_FREQ_Q = 8 * 59049 ∧
    BOUNDARY_FREQ_Q = ((2 : ℚ) ^ 3) * ((3 : ℚ) ^ 10) := by
  unfold sizeFreqK1 N_STAR_Q BOUNDARY_FREQ_Q BASE_FREQ_Q PHI9_Q
  norm_num

theorem p_vs_np_k1_frequency_table :
    sizeFreqK1 1 = 72 ∧
    sizeFreqK1 9 = 648 ∧
    sizeFreqK1 81 = 5832 ∧
    sizeFreqK1 729 = 52488 ∧
    sizeFreqK1 6561 = 472392 ∧
    sizeFreqK1 59049 = 4251528 := by
  unfold sizeFreqK1 BASE_FREQ_Q PHI9_Q
  norm_num

theorem boundary_transition (n9 : ℚ) :
    (n9 ≤ N_STAR_Q) ∨ (N_STAR_Q < n9) := by
  exact le_or_gt n9 N_STAR_Q

end CanonBase9.MillenniumPvsNP
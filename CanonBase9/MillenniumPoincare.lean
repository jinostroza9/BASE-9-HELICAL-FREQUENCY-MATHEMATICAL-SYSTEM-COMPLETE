import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.MillenniumPoincare

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def BASE_S3_Q : ℚ := 243 / 2

def sphereS3FreqK (k : Nat) : ℚ :=
  BASE_S3_Q * (PHI9_Q ^ k)

def surgeryFreqK (n : ℚ) (k : Nat) : ℚ :=
  (81 / 2) * n * (PHI9_Q ^ k)

theorem relation_pi9_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem sphere_s3_k1_is_216 :
    sphereS3FreqK 1 = 216 := by
  unfold sphereS3FreqK BASE_S3_Q PHI9_Q
  norm_num

theorem verification_216_s3 :
    sphereS3FreqK 1 = 6 * U9_Q ∧
    sphereS3FreqK 1 * (3 / 2) = THETA9_Q ∧
    sphereS3FreqK 1 = ((6 : ℚ) ^ 3) ∧
    ((6 : ℚ) ^ 3) = ((2 : ℚ) ^ 3) * ((3 : ℚ) ^ 3) := by
  unfold sphereS3FreqK BASE_S3_Q PHI9_Q U9_Q THETA9_Q
  norm_num

theorem multiple_of_u9_in_s3 (m : ℤ) :
    ∃ k_u9 : ℤ, sphereS3FreqK 1 * (m : ℚ) = U9_Q * (k_u9 : ℚ) := by
  refine ⟨6 * m, ?_⟩
  have h216 : sphereS3FreqK 1 = 216 := by
    unfold sphereS3FreqK BASE_S3_Q PHI9_Q
    norm_num
  rw [h216]
  unfold U9_Q
  push_cast
  ring

end CanonBase9.MillenniumPoincare

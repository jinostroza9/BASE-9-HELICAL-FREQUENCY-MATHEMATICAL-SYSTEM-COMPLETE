import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.CanonicalGeometry

def CANONICAL_CIRCLE : ℚ := 324
def EUCLIDEAN_CIRCLE : ℚ := 360
def CANONICAL_TO_EUCLIDEAN_FACTOR : ℚ := 10 / 9
def EUCLIDEAN_TO_CANONICAL_FACTOR : ℚ := 9 / 10
def PHI9_Q : ℚ := 16 / 9

def canonicalToEuclidean (canonicalAngle : ℚ) : ℚ :=
  canonicalAngle * CANONICAL_TO_EUCLIDEAN_FACTOR

def euclideanToCanonical (euclideanAngle : ℚ) : ℚ :=
  euclideanAngle * EUCLIDEAN_TO_CANONICAL_FACTOR

def canonicalAngularStep (nAngles : ℚ) : ℚ :=
  CANONICAL_CIRCLE / nAngles

theorem canonical_circle_to_euclidean :
    canonicalToEuclidean CANONICAL_CIRCLE = EUCLIDEAN_CIRCLE := by
  unfold canonicalToEuclidean CANONICAL_TO_EUCLIDEAN_FACTOR CANONICAL_CIRCLE EUCLIDEAN_CIRCLE
  norm_num

theorem euclidean_to_canonical_circle :
    euclideanToCanonical EUCLIDEAN_CIRCLE = CANONICAL_CIRCLE := by
  unfold euclideanToCanonical EUCLIDEAN_TO_CANONICAL_FACTOR EUCLIDEAN_CIRCLE CANONICAL_CIRCLE
  norm_num

theorem inverse_conversion (ang : ℚ) :
    euclideanToCanonical (canonicalToEuclidean ang) = ang := by
  unfold euclideanToCanonical canonicalToEuclidean EUCLIDEAN_TO_CANONICAL_FACTOR CANONICAL_TO_EUCLIDEAN_FACTOR
  ring

theorem twelve_angles_step :
    canonicalAngularStep 12 = 27 := by
  unfold canonicalAngularStep CANONICAL_CIRCLE
  norm_num

theorem inverse_conversion_factors :
    CANONICAL_TO_EUCLIDEAN_FACTOR * EUCLIDEAN_TO_CANONICAL_FACTOR = 1 := by
  unfold CANONICAL_TO_EUCLIDEAN_FACTOR EUCLIDEAN_TO_CANONICAL_FACTOR
  norm_num

theorem euclidean_inverse_conversion (ang : ℚ) :
    canonicalToEuclidean (euclideanToCanonical ang) = ang := by
  unfold canonicalToEuclidean euclideanToCanonical CANONICAL_TO_EUCLIDEAN_FACTOR EUCLIDEAN_TO_CANONICAL_FACTOR
  ring

theorem nine_angles_step :
    canonicalAngularStep 9 = 36 := by
  unfold canonicalAngularStep CANONICAL_CIRCLE
  norm_num

theorem four_angles_step :
    canonicalAngularStep 4 = 81 := by
  unfold canonicalAngularStep CANONICAL_CIRCLE
  norm_num

end CanonBase9.CanonicalGeometry
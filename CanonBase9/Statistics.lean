import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Statistics

def MU_9 : ℚ := 81 / 2
def SIGMA_9 : ℚ := 1 / 9
def CONFIDENCE_LEVEL_9 : ℚ := 9 / 10
def PHI9_Q : ℚ := 16 / 9

def rationalMean (xs : List ℚ) : ℚ :=
  if xs.length = 0 then 0 else xs.sum / (xs.length : ℚ)

def sumSquaredDeviations (xs : List ℚ) (mu : ℚ) : ℚ :=
  (xs.map (fun x => (x - mu) ^ 2)).sum

def rationalBaseVariance (xs : List ℚ) : ℚ :=
  if xs.length = 0 then 0 else sumSquaredDeviations xs (rationalMean xs) / (xs.length : ℚ)

def rationalRange (minVal maxVal : ℚ) : ℚ :=
  maxVal - minVal

theorem rational_mean_example :
    rationalMean [2, 4, 6] = 4 := by
  unfold rationalMean
  norm_num

theorem base_variance_constant :
    rationalBaseVariance [5, 5, 5, 5] = 0 := by
  unfold rationalBaseVariance sumSquaredDeviations rationalMean
  norm_num

theorem rational_range_symmetric (a b : ℚ) :
    rationalRange a b + rationalRange b a = 0 := by
  unfold rationalRange
  ring

theorem rational_mean_empty :
    rationalMean [] = 0 := by
  unfold rationalMean
  simp

theorem base_variance_empty :
    rationalBaseVariance [] = 0 := by
  unfold rationalBaseVariance
  simp

theorem sum_squared_deviations_constant :
    sumSquaredDeviations [5, 5, 5, 5] 5 = 0 := by
  unfold sumSquaredDeviations
  norm_num

end CanonBase9.Statistics

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.HelicalTime

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def E9_Q : ℚ := 9
def T9_Q : ℚ := 1 / 3
def N09_Q : ℚ := 9 / 10
def F0_Q : ℚ := 81 / 2
def T_UC_Q : ℚ := 54

def timeBase9 (t10 : ℚ) : ℚ :=
  t10 * N09_Q

def timeBase10 (t9 : ℚ) : ℚ :=
  t9 / N09_Q

def periodFromFrequency (f9 : ℚ) : ℚ :=
  1 / f9

def canonicalTime (t9 : ℚ) : ℚ :=
  t9 / T_UC_Q

def timeFromCanonical (tCan : ℚ) : ℚ :=
  tCan * T_UC_Q

def shmPeriod (omega9 : ℚ) : ℚ :=
  2 * PI9_Q / omega9

def squaredPendulumPeriod (l9 g9 : ℚ) : ℚ :=
  4 * PI9_Q * PI9_Q * l9 / g9

def halfLife (lambda9 : ℚ) : ℚ :=
  1 / lambda9

theorem round_trip_time_conversion (t10 : ℚ) :
    timeBase10 (timeBase9 t10) = t10 := by
  unfold timeBase10 timeBase9 N09_Q
  norm_num

theorem round_trip_canonical_conversion (tCan : ℚ) :
    canonicalTime (timeFromCanonical tCan) = tCan := by
  unfold canonicalTime timeFromCanonical T_UC_Q
  norm_num

theorem half_life_inverse_frequency (f9 : ℚ) (hf : f9 ≠ 0) :
    halfLife (periodFromFrequency f9) = f9 := by
  unfold halfLife periodFromFrequency
  field_simp [hf]

theorem octave_three_base9_frequency :
    F0_Q * (2 ^ 3) = 324 := by
  unfold F0_Q
  norm_num

end CanonBase9.HelicalTime
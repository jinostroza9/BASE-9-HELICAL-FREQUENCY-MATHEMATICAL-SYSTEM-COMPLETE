import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



namespace CanonBase9.Series

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

def helicalFibonacciTerm (n : Nat) : ℚ :=
  PHI9_Q ^ n

def geometricSequenceTerm (a r : ℚ) (n : Nat) : ℚ :=
  a * (r ^ n)

def arithmeticSequenceTerm (a d : ℚ) (n : Nat) : ℚ :=
  a + (n : ℚ) * d

def finiteGeometricSum (a r : ℚ) (n : Nat) : ℚ :=
  a * (1 - r ^ n) / (1 - r)

def finiteArithmeticSum (a d : ℚ) (n : Nat) : ℚ :=
  (n : ℚ) * (2 * a + ((n : ℚ) - 1) * d) / 2

theorem fibonacci_zero_is_one :
    helicalFibonacciTerm 0 = 1 := by
  unfold helicalFibonacciTerm
  simp

theorem fibonacci_one_is_phi9 :
    helicalFibonacciTerm 1 = 16 / 9 := by
  unfold helicalFibonacciTerm PHI9_Q
  norm_num

theorem fibonacci_two_is_pi9 :
    helicalFibonacciTerm 2 = PI9_Q := by
  unfold helicalFibonacciTerm PHI9_Q PI9_Q
  norm_num

theorem arithmetic_sequence_at_zero (a d : ℚ) :
    arithmeticSequenceTerm a d 0 = a := by
  unfold arithmeticSequenceTerm
  simp

theorem geometric_sum_one_term (a r : ℚ) (hr : 1 - r ≠ 0) :
    finiteGeometricSum a r 1 = a := by
  unfold finiteGeometricSum
  field_simp [hr]

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem theta9_is_nine_times_u9 :
    THETA9_Q = 9 * U9_Q := by
  unfold THETA9_Q U9_Q
  norm_num

theorem fibonacci_next_step (n : Nat) :
    helicalFibonacciTerm (n + 1) = helicalFibonacciTerm n * PHI9_Q := by
  unfold helicalFibonacciTerm
  simp [pow_succ, mul_comm]

theorem geometric_sequence_at_zero (a r : ℚ) :
    geometricSequenceTerm a r 0 = a := by
  unfold geometricSequenceTerm
  simp

theorem geometric_sum_zero (a r : ℚ) :
    finiteGeometricSum a r 0 = 0 := by
  unfold finiteGeometricSum
  simp

theorem arithmetic_sum_zero (a d : ℚ) :
    finiteArithmeticSum a d 0 = 0 := by
  unfold finiteArithmeticSum
  simp

theorem arithmetic_sum_one_term (a d : ℚ) :
    finiteArithmeticSum a d 1 = a := by
  unfold finiteArithmeticSum
  norm_num

end CanonBase9.Series
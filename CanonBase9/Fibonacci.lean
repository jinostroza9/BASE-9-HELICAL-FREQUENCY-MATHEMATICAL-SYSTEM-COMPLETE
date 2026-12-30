import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Fibonacci

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def F0_Q : ℚ := 81 / 2

def helicalFibonacci (n : Nat) : ℚ :=
  PHI9_Q ^ n

def binetFibonacci (n : Nat) : ℚ :=
  PHI9_Q ^ n

def inverseFibonacci (n : Nat) : ℚ :=
  F0_Q * (PHI9_Q ^ n)⁻¹

theorem fibonacci_zero :
    helicalFibonacci 0 = 1 := by
  unfold helicalFibonacci
  simp

theorem fibonacci_one :
    helicalFibonacci 1 = 16 / 9 := by
  unfold helicalFibonacci PHI9_Q
  norm_num

theorem fibonacci_two_is_pi9 :
    helicalFibonacci 2 = PI9_Q := by
  unfold helicalFibonacci PHI9_Q PI9_Q
  norm_num

theorem fibonacci_binet_equivalent (n : Nat) :
    binetFibonacci n = helicalFibonacci n := by
  rfl

theorem fibonacci_multiplicative (m n : Nat) :
    helicalFibonacci (m + n) = helicalFibonacci m * helicalFibonacci n := by
  unfold helicalFibonacci
  exact pow_add PHI9_Q m n

theorem inverse_fibonacci_zero :
    inverseFibonacci 0 = 81 / 2 := by
  unfold inverseFibonacci F0_Q
  norm_num

theorem inverse_fibonacci_one :
    inverseFibonacci 1 = 729 / 32 := by
  unfold inverseFibonacci F0_Q PHI9_Q
  norm_num

theorem fibonacci_binet_multiplicative (m n : Nat) :
    binetFibonacci (m + n) = binetFibonacci m * binetFibonacci n := by
  unfold binetFibonacci
  exact pow_add PHI9_Q m n

end CanonBase9.Fibonacci

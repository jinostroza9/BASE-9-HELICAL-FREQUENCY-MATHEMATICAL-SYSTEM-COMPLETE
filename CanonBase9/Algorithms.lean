import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `Algorithms` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Algorithms

def PHI9_Q : ℚ := 16 / 9

def fibonacciDP : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacciDP n + fibonacciDP (n + 1)

def linearSearchAux (xs : List ℚ) (target : ℚ) (idx : Int) : Int :=
  match xs with
  | [] => -1
  | x :: rest =>
      if x = target then idx
      else linearSearchAux rest target (idx + 1)

def linearSearch (xs : List ℚ) (target : ℚ) : Int :=
  linearSearchAux xs target 0

def helicalSort (xs : List ℚ) : List ℚ :=
  xs.mergeSort (fun a b => decide (a ≤ b))

theorem fibonacci_dp_zero :
    fibonacciDP 0 = 0 := by
  rfl

theorem fibonacci_dp_one :
    fibonacciDP 1 = 1 := by
  rfl

theorem fibonacci_dp_six :
    fibonacciDP 6 = 8 := by
  decide

theorem linear_search_empty (target : ℚ) :
    linearSearch [] target = -1 := by
  rfl

theorem linear_search_found :
    linearSearch [10, 20, 30] 20 = 1 := by
  decide

theorem linear_search_not_found :
    linearSearch [10, 20, 30] 99 = -1 := by
  decide

theorem helical_sort_length (xs : List ℚ) :
    (helicalSort xs).length = xs.length := by
  unfold helicalSort
  simp

theorem fibonacci_dp_five :
    fibonacciDP 5 = 5 := by
  decide

theorem helical_sort_empty :
    helicalSort [] = [] := by
  simp [helicalSort, List.mergeSort_nil]

theorem phi9_squared_exact :
    PHI9_Q * PHI9_Q = 256 / 81 := by
  unfold PHI9_Q
  norm_num

end CanonBase9.Algorithms

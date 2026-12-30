import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.RepresentationTheory

def PI9_Q : ℚ := 256 / 81

def su2Dimension (j : ℚ) : ℚ :=
  2 * j + 1

def diagonalTrace2 (a d : ℚ) : ℚ :=
  a + d

def diagonalScalar2 (c a d : ℚ) : ℚ :=
  c * a + c * d

theorem su2_dimension_spin_zero :
    su2Dimension 0 = 1 := by
  unfold su2Dimension
  norm_num

theorem su2_dimension_spin_half :
    su2Dimension (1 / 2) = 2 := by
  unfold su2Dimension
  norm_num

theorem diagonal_trace_commutative (a d : ℚ) :
    diagonalTrace2 a d = diagonalTrace2 d a := by
  unfold diagonalTrace2
  ring

theorem scalar_trace_factorizable (c a d : ℚ) :
    diagonalScalar2 c a d = c * diagonalTrace2 a d := by
  unfold diagonalScalar2 diagonalTrace2
  ring

theorem su2_dimension_spin_one :
    su2Dimension 1 = 3 := by
  unfold su2Dimension
  norm_num

theorem opposite_diagonal_trace_zero (a : ℚ) :
    diagonalTrace2 a (-a) = 0 := by
  unfold diagonalTrace2
  ring

theorem pi9_scalar_identity_trace :
    diagonalScalar2 PI9_Q 1 1 = 512 / 81 := by
  unfold diagonalScalar2 PI9_Q
  norm_num

end CanonBase9.RepresentationTheory

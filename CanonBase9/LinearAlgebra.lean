import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Module `LinearAlgebra` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.LinearAlgebra

def PHI9_Q : ℚ := 16 / 9
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324
def ROT_FACTOR_9 : ℚ := 9 / 8

def helicalNormSq2 (u1 u2 : ℚ) (k : ℤ) : ℚ :=
  (u1 ^ 2 + u2 ^ 2) * (PHI9_Q ^ (2 * k))

def helicalInnerProduct2 (u1 u2 v1 v2 : ℚ) (k : ℤ) : ℚ :=
  (u1 * v1 + u2 * v2) * (PHI9_Q ^ k)

def determinant2x2 (a11 a12 a21 a22 : ℚ) : ℚ :=
  a11 * a22 - a12 * a21

def determinant3x3
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℚ) : ℚ :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

theorem determinant_identity_2x2 :
    determinant2x2 1 0 0 1 = 1 := by
  unfold determinant2x2
  norm_num

theorem determinant_identity_3x3 :
    determinant3x3 1 0 0 0 1 0 0 0 1 = 1 := by
  unfold determinant3x3
  norm_num

theorem inner_product_orthogonal_k0 :
    helicalInnerProduct2 1 0 0 1 0 = 0 := by
  unfold helicalInnerProduct2
  norm_num

theorem norm_sq_k0 (u1 u2 : ℚ) :
    helicalNormSq2 u1 u2 0 = u1 ^ 2 + u2 ^ 2 := by
  unfold helicalNormSq2
  simp

theorem inner_product_symmetric (u1 u2 v1 v2 : ℚ) (k : ℤ) :
    helicalInnerProduct2 u1 u2 v1 v2 k =
      helicalInnerProduct2 v1 v2 u1 u2 k := by
  unfold helicalInnerProduct2
  ring

theorem rot_factor_9_inverse_eight_ninths :
    ROT_FACTOR_9 * (8 / 9) = 1 := by
  unfold ROT_FACTOR_9
  norm_num

theorem determinant_2x2_diagonal (a d : ℚ) :
    determinant2x2 a 0 0 d = a * d := by
  unfold determinant2x2
  ring

theorem norm_sq_3_4_k0 :
    helicalNormSq2 3 4 0 = 25 := by
  unfold helicalNormSq2
  norm_num

end CanonBase9.LinearAlgebra
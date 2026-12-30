import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Module `ComplexAnalysis` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.ComplexAnalysis

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def E9_AC : ℚ := 9
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

abbrev ComplexQ := ℚ × ℚ

def complexAdd (z1 z2 : ComplexQ) : ComplexQ :=
  (z1.1 + z2.1, z1.2 + z2.2)

def complexSub (z1 z2 : ComplexQ) : ComplexQ :=
  (z1.1 - z2.1, z1.2 - z2.2)

def complexMul (z1 z2 : ComplexQ) : ComplexQ :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def complexConj (z : ComplexQ) : ComplexQ :=
  (z.1, -z.2)

def complexModSq (z : ComplexQ) : ℚ :=
  z.1 ^ 2 + z.2 ^ 2

theorem complex_add_commutative (z1 z2 : ComplexQ) :
    complexAdd z1 z2 = complexAdd z2 z1 := by
  unfold complexAdd
  ext <;> exact add_comm _ _

theorem complex_mul_commutative (z1 z2 : ComplexQ) :
    complexMul z1 z2 = complexMul z2 z1 := by
  unfold complexMul
  ext <;> ring

theorem conj_involutive (z : ComplexQ) :
    complexConj (complexConj z) = z := by
  unfold complexConj
  ext <;> simp

theorem product_with_conj_is_mod_sq (z : ComplexQ) :
    (complexMul z (complexConj z)).1 = complexModSq z ∧
    (complexMul z (complexConj z)).2 = 0 := by
  unfold complexMul complexConj complexModSq
  constructor <;> ring

theorem mod_sq_nonnegative (z : ComplexQ) :
    0 ≤ complexModSq z := by
  unfold complexModSq
  positivity

theorem complex_sub_antisymmetric (z1 z2 : ComplexQ) :
    (complexSub z1 z2).1 = -((complexSub z2 z1).1) ∧
    (complexSub z1 z2).2 = -((complexSub z2 z1).2) := by
  unfold complexSub
  constructor <;> ring

theorem mod_sq_origin :
    complexModSq (0, 0) = 0 := by
  unfold complexModSq
  norm_num

theorem e9_ac_positive :
    0 < E9_AC := by
  unfold E9_AC
  norm_num

end CanonBase9.ComplexAnalysis

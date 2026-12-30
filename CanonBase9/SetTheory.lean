import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`SetTheory` module of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.SetTheory

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def MEMBERSHIP_THRESHOLD_9 : ℤ := 4
def EMPTY_CARDINALITY_9 : ℚ := 1

def gradedMember9 (degree : ℤ) : Bool :=
  decide (MEMBERSHIP_THRESHOLD_9 ≤ degree)

def helicalNegation9 (value : ℤ) : ℤ :=
  8 - value

def gradedUnion9 (g1 g2 : ℤ) : ℤ :=
  max g1 g2

def gradedIntersection9 (g1 g2 : ℤ) : ℤ :=
  min g1 g2

theorem membership_threshold_at_four :
    gradedMember9 4 = true := by
  unfold gradedMember9 MEMBERSHIP_THRESHOLD_9
  decide

theorem below_threshold_not_member :
    gradedMember9 3 = false := by
  unfold gradedMember9 MEMBERSHIP_THRESHOLD_9
  decide

theorem helical_negation_involutive (value : ℤ) :
    helicalNegation9 (helicalNegation9 value) = value := by
  unfold helicalNegation9
  ring

theorem graded_union_commutative (g1 g2 : ℤ) :
    gradedUnion9 g1 g2 = gradedUnion9 g2 g1 := by
  unfold gradedUnion9
  exact max_comm g1 g2

theorem graded_intersection_commutative (g1 g2 : ℤ) :
    gradedIntersection9 g1 g2 = gradedIntersection9 g2 g1 := by
  unfold gradedIntersection9
  exact min_comm g1 g2

theorem empty_cardinality_is_one :
    EMPTY_CARDINALITY_9 = 1 := by
  unfold EMPTY_CARDINALITY_9
  rfl

theorem pi9_phi9_squared_set_theory :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

end CanonBase9.SetTheory
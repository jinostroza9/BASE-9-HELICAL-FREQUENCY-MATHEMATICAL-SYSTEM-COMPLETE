import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `Probability` module of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Probability

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def MU_9 : ℚ := 81 / 2
def SIGMA_9 : ℚ := 1 / 9
def E9_PROB : ℚ := 9
def PI9_Q : ℚ := 256 / 81
def PHI9_Q : ℚ := 16 / 9

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def conditionalProbability (pAandB pB : ℚ) : ℚ :=
  pAandB / pB

def bayesTheorem (pBgivenA pA pB : ℚ) : ℚ :=
  (pBgivenA * pA) / pB

def complementProbability (pA : ℚ) : ℚ :=
  1 - pA

def unionProbability (pA pB pAandB : ℚ) : ℚ :=
  pA + pB - pAandB

def intersectionProbability (pA pBgivenA : ℚ) : ℚ :=
  pBgivenA * pA

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem complement_sum_one (pA : ℚ) :
    pA + complementProbability pA = 1 := by
  unfold complementProbability
  ring

theorem joint_union_symmetric (pA pB pAandB : ℚ) :
    unionProbability pA pB pAandB = unionProbability pB pA pAandB := by
  unfold unionProbability
  ring

theorem bayes_intersection_coherence (pBgivenA pA pB : ℚ) (hpB : pB ≠ 0) :
    bayesTheorem pBgivenA pA pB * pB = intersectionProbability pA pBgivenA := by
  unfold bayesTheorem intersectionProbability
  field_simp [hpB]

theorem mean_is_forty_and_a_half :
    MU_9 = 81 / 2 := by
  unfold MU_9
  norm_num

-- ============================================================
-- 4. EXTENSIONS: CONDITIONAL PROBABILITY
-- ============================================================

theorem conditional_one (pAandB : ℚ) :
    conditionalProbability pAandB 1 = pAandB := by
  unfold conditionalProbability
  norm_num

theorem conditional_reconstructs (pAandB pB : ℚ) (hpB : pB ≠ 0) :
    conditionalProbability pAandB pB * pB = pAandB := by
  unfold conditionalProbability
  field_simp [hpB]

-- ============================================================
-- 5. EXTENSIONS: BAYES' THEOREM
-- ============================================================

theorem bayes_one (pBgivenA pA : ℚ) :
    bayesTheorem pBgivenA pA 1 = pBgivenA * pA := by
  unfold bayesTheorem
  norm_num

theorem bayes_intersection (pBgivenA pA pB : ℚ) (hpB : pB ≠ 0) :
    bayesTheorem pBgivenA pA pB = intersectionProbability pA pBgivenA / pB := by
  unfold bayesTheorem intersectionProbability
  field_simp [hpB]

-- ============================================================
-- 6. EXTENSIONS: COMPLEMENT
-- ============================================================

theorem complement_zero :
    complementProbability 0 = 1 := by
  unfold complementProbability
  norm_num

theorem complement_one :
    complementProbability 1 = 0 := by
  unfold complementProbability
  norm_num

theorem complement_involutive (pA : ℚ) :
    complementProbability (complementProbability pA) = pA := by
  unfold complementProbability
  ring

-- ============================================================
-- 7. EXTENSIONS: UNION
-- ============================================================

theorem union_right_identity (pA : ℚ) :
    unionProbability pA 0 0 = pA := by
  unfold unionProbability
  ring

theorem union_left_identity (pB : ℚ) :
    unionProbability 0 pB 0 = pB := by
  unfold unionProbability
  ring

theorem union_disjoint (pA pB : ℚ) :
    unionProbability pA pB 0 = pA + pB := by
  unfold unionProbability
  ring

theorem union_idempotent (pA : ℚ) :
    unionProbability pA pA pA = pA := by
  unfold unionProbability
  ring

-- ============================================================
-- 8. EXTENSIONS: INTERSECTION
-- ============================================================

theorem intersection_right_one (pA : ℚ) :
    intersectionProbability pA 1 = pA := by
  unfold intersectionProbability
  ring

theorem intersection_left_one (pBgivenA : ℚ) :
    intersectionProbability 1 pBgivenA = pBgivenA := by
  unfold intersectionProbability
  ring

theorem intersection_commutative (pA pBgivenA : ℚ) :
    intersectionProbability pA pBgivenA = intersectionProbability pBgivenA pA := by
  unfold intersectionProbability
  ring

-- ============================================================
-- 9. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem mu9_double_is_81 :
    MU_9 * 2 = 81 := by
  unfold MU_9
  norm_num

theorem mu9_double_is_E9_squared :
    MU_9 * 2 = E9_PROB ^ 2 := by
  unfold MU_9 E9_PROB
  norm_num

theorem sigma9_times_nine :
    SIGMA_9 * 9 = 1 := by
  unfold SIGMA_9
  norm_num

-- ============================================================
-- 10. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem MU_pos : 0 < MU_9 := by
  unfold MU_9
  norm_num

theorem SIGMA_pos : 0 < SIGMA_9 := by
  unfold SIGMA_9
  norm_num

theorem E9_pos : 0 < E9_PROB := by
  unfold E9_PROB
  norm_num

theorem PI9_pos : 0 < PI9_Q := by
  unfold PI9_Q
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem PI9_gt_three : 3 < PI9_Q := by
  unfold PI9_Q
  norm_num

theorem MU_gt_forty : 40 < MU_9 := by
  unfold MU_9
  norm_num

end CanonBase9.Probability

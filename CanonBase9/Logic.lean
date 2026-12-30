import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Logic

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def DEFAULT_THRESHOLD : Nat := 4
def MAX_VALUE_V9 : Nat := 8
def CARDINALITY_V9 : ℤ := 9
def NEUTRAL_WEIGHT_Q : ℚ := 4 / 9

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def neg9 (a : Nat) : Nat :=
  8 - a

def and9 (a b : Nat) : Nat :=
  min a b

def or9 (a b : Nat) : Nat :=
  max a b

def imp9 (a b : Nat) : Nat :=
  max (neg9 a) b

def iff9 (a b : Nat) : Nat :=
  min (imp9 a b) (imp9 b a)

def isTrue (a : Nat) (threshold : Nat := DEFAULT_THRESHOLD) : Bool :=
  decide (threshold ≤ a)

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem neg9_involutive_in_v9 (a : Nat) (ha : a ≤ 8) :
    neg9 (neg9 a) = a := by
  unfold neg9
  omega

theorem and9_commutative (a b : Nat) :
    and9 a b = and9 b a := by
  unfold and9
  exact Nat.min_comm a b

theorem or9_commutative (a b : Nat) :
    or9 a b = or9 b a := by
  unfold or9
  exact Nat.max_comm a b

theorem imp9_from_zero (b : Nat) (hb : b ≤ 8) :
    imp9 0 b = 8 := by
  unfold imp9 neg9
  omega

theorem truth_threshold_four :
    isTrue 4 = true ∧ isTrue 3 = false := by
  unfold isTrue DEFAULT_THRESHOLD
  decide

-- ============================================================
-- 4. EXTENSIONS: neg9
-- ============================================================

theorem neg9_zero :
    neg9 0 = 8 := by
  unfold neg9
  norm_num

theorem neg9_eight :
    neg9 8 = 0 := by
  unfold neg9
  norm_num

theorem neg9_four :
    neg9 4 = 4 := by
  unfold neg9
  norm_num

theorem neg9_bounded (a : Nat) (_ha : a ≤ 8) :
    neg9 a ≤ 8 := by
  unfold neg9
  simp

-- ============================================================
-- 5. EXTENSIONS: and9
-- ============================================================

theorem and9_associative (a b c : Nat) :
    and9 (and9 a b) c = and9 a (and9 b c) := by
  unfold and9
  exact Nat.min_assoc a b c

theorem and9_idempotent (a : Nat) :
    and9 a a = a := by
  unfold and9
  exact Nat.min_self a

theorem and9_with_eight (a : Nat) (ha : a ≤ 8) :
    and9 a 8 = a := by
  unfold and9
  exact Nat.min_eq_left ha

theorem and9_with_zero (a : Nat) :
    and9 a 0 = 0 := by
  unfold and9
  exact Nat.min_zero a

-- ============================================================
-- 6. EXTENSIONS: or9
-- ============================================================

theorem or9_associative (a b c : Nat) :
    or9 (or9 a b) c = or9 a (or9 b c) := by
  unfold or9
  exact Nat.max_assoc a b c

theorem or9_idempotent (a : Nat) :
    or9 a a = a := by
  unfold or9
  exact Nat.max_self a

theorem or9_with_zero (a : Nat) :
    or9 a 0 = a := by
  unfold or9
  exact Nat.max_zero a

theorem or9_with_eight (a : Nat) (ha : a ≤ 8) :
    or9 a 8 = 8 := by
  unfold or9
  exact Nat.max_eq_right ha

-- ============================================================
-- 7. EXTENSIONS: imp9
-- ============================================================

theorem imp9_with_eight (a : Nat) (ha : a ≤ 8) :
    imp9 a 8 = 8 := by
  unfold imp9
  exact Nat.max_eq_right (neg9_bounded a ha)

theorem imp9_from_eight (b : Nat) (hb : b ≤ 8) :
    imp9 8 b = b := by
  unfold imp9 neg9
  omega

theorem imp9_reflexive (a : Nat) :
    imp9 a a = max (8 - a) a := by
  rfl

theorem imp9_reflexive_eight :
    imp9 8 8 = 8 := by
  unfold imp9 neg9
  norm_num

theorem imp9_reflexive_zero :
    imp9 0 0 = 8 := by
  unfold imp9 neg9
  norm_num

-- ============================================================
-- 8. EXTENSIONS: iff9
-- ============================================================

theorem iff9_commutative (a b : Nat) :
    iff9 a b = iff9 b a := by
  unfold iff9
  rw [Nat.min_comm]

theorem iff9_reflexive (a : Nat) :
    iff9 a a = imp9 a a := by
  unfold iff9
  rw [Nat.min_self]

theorem iff9_reflexive_eight :
    iff9 8 8 = 8 := by
  unfold iff9 imp9 neg9
  norm_num

theorem iff9_reflexive_zero :
    iff9 0 0 = 8 := by
  unfold iff9 imp9 neg9
  norm_num

theorem iff9_zero_eight :
    iff9 0 8 = 0 := by
  unfold iff9 imp9 neg9
  norm_num

-- ============================================================
-- 9. EXTENSIONS: isTrue
-- ============================================================

theorem isTrue_eight :
    isTrue 8 = true := by
  unfold isTrue DEFAULT_THRESHOLD
  decide

theorem isTrue_zero :
    isTrue 0 = false := by
  unfold isTrue DEFAULT_THRESHOLD
  decide

theorem isTrue_definition (a : Nat) :
    isTrue a = decide (4 ≤ a) := by
  unfold isTrue DEFAULT_THRESHOLD
  rfl

-- ============================================================
-- 10. EXTENSIONS: CONSTANT RELATIONS
-- ============================================================

theorem threshold_value :
    DEFAULT_THRESHOLD = 4 := by
  unfold DEFAULT_THRESHOLD
  rfl

theorem max_value_value :
    MAX_VALUE_V9 = 8 := by
  unfold MAX_VALUE_V9
  rfl

theorem cardinality_value :
    CARDINALITY_V9 = 9 := by
  unfold CARDINALITY_V9
  rfl

theorem neutral_weight_value :
    NEUTRAL_WEIGHT_Q = 4 / 9 := by
  unfold NEUTRAL_WEIGHT_Q
  rfl

-- ============================================================
-- 11. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem THRESHOLD_le_MAX :
    DEFAULT_THRESHOLD ≤ MAX_VALUE_V9 := by
  unfold DEFAULT_THRESHOLD MAX_VALUE_V9
  norm_num

theorem WEIGHT_pos : 0 < NEUTRAL_WEIGHT_Q := by
  unfold NEUTRAL_WEIGHT_Q
  norm_num

theorem WEIGHT_lt_one : NEUTRAL_WEIGHT_Q < 1 := by
  unfold NEUTRAL_WEIGHT_Q
  norm_num

end CanonBase9.Logic

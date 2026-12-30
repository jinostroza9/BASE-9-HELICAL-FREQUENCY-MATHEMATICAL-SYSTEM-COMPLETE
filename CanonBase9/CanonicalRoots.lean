import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.CanonicalRoots

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def DEFAULT_PRECISION : Nat := 9 ^ 6
def HIGH_PRECISION : Nat := 9 ^ 9
def LOW_PRECISION : Nat := 9 ^ 3
def MEDIUM_PRECISION : Nat := 9 ^ 4
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

-- ============================================================
-- 2. INTEGER POWERS
-- ============================================================

def integerPower (base : ℚ) (k : Nat) : ℚ :=
  base ^ k

/-- Exact root predicate: `a` is an exact n-th root of `b` if `a^n = b`. -/
def isExactRoot (a : ℚ) (n : Nat) (b : ℚ) : Prop :=
  a ^ n = b

-- ============================================================
-- 3. PRECISIONS OF 9
-- ============================================================

theorem default_precision_value :
    DEFAULT_PRECISION = 531441 := by
  unfold DEFAULT_PRECISION
  norm_num

theorem high_precision_value :
    HIGH_PRECISION = 387420489 := by
  unfold HIGH_PRECISION
  norm_num

theorem low_precision_value :
    LOW_PRECISION = 729 := by
  unfold LOW_PRECISION
  norm_num

theorem medium_precision_value :
    MEDIUM_PRECISION = 6561 := by
  unfold MEDIUM_PRECISION
  norm_num

theorem high_over_default_precision :
    HIGH_PRECISION = DEFAULT_PRECISION * 9 ^ 3 := by
  unfold HIGH_PRECISION DEFAULT_PRECISION
  norm_num

-- ============================================================
-- 4. EXACT ROOTS BY POWER
-- ============================================================

theorem exact_square_root_16 :
    (4 : ℚ) ^ 2 = 16 := by
  norm_num

theorem exact_square_root_25 :
    (5 : ℚ) ^ 2 = 25 := by
  norm_num

theorem exact_square_root_64 :
    (8 : ℚ) ^ 2 = 64 := by
  norm_num

theorem exact_square_root_81 :
    (9 : ℚ) ^ 2 = 81 := by
  norm_num

theorem exact_square_root_256 :
    (16 : ℚ) ^ 2 = 256 := by
  norm_num

theorem exact_square_root_6561 :
    (81 : ℚ) ^ 2 = 6561 := by
  norm_num

theorem exact_cube_root_27 :
    (3 : ℚ) ^ 3 = 27 := by
  norm_num

theorem exact_cube_root_8 :
    (2 : ℚ) ^ 3 = 8 := by
  norm_num

theorem exact_cube_root_729 :
    (9 : ℚ) ^ 3 = 729 := by
  norm_num

theorem exact_fourth_root_16 :
    (2 : ℚ) ^ 4 = 16 := by
  norm_num

theorem exact_fourth_root_81 :
    (3 : ℚ) ^ 4 = 81 := by
  norm_num

theorem exact_sixth_root_531441 :
    (9 : ℚ) ^ 6 = 531441 := by
  norm_num

theorem exact_ninth_root_387420489 :
    (9 : ℚ) ^ 9 = 387420489 := by
  norm_num

-- ============================================================
-- 5. POWERS OF PHI9
-- ============================================================

theorem phi9_squared_value :
    integerPower PHI9_Q 2 = 256 / 81 := by
  unfold integerPower PHI9_Q
  norm_num

theorem phi9_cubed_value :
    integerPower PHI9_Q 3 = 4096 / 729 := by
  unfold integerPower PHI9_Q
  norm_num

theorem phi9_fourth_value :
    integerPower PHI9_Q 4 = 65536 / 6561 := by
  unfold integerPower PHI9_Q
  norm_num

theorem phi9_squared_is_pi9 :
    integerPower PHI9_Q 2 = PI9_Q := by
  unfold integerPower PHI9_Q PI9_Q
  norm_num

-- ============================================================
-- 6. ALGEBRAIC PROPERTIES OF POWERS
-- ============================================================

theorem power_zero (base : ℚ) :
    integerPower base 0 = 1 := by
  simp [integerPower]

theorem power_one (base : ℚ) :
    integerPower base 1 = base := by
  simp [integerPower]

theorem power_addition (base : ℚ) (m n : Nat) :
    integerPower base (m + n) =
      integerPower base m * integerPower base n := by
  simp [integerPower, pow_add]

theorem power_product (a b : ℚ) (k : Nat) :
    integerPower (a * b) k =
      integerPower a k * integerPower b k := by
  simp [integerPower, mul_pow]

theorem power_quotient (a b : ℚ) (k : Nat) (_hb : b ≠ 0) :
    integerPower (a / b) k =
      integerPower a k / integerPower b k := by
  simp [integerPower, div_pow]

theorem power_positive (base : ℚ) (k : Nat) (h : 0 < base) :
    0 < integerPower base k := by
  unfold integerPower
  exact pow_pos h k

theorem power_nonneg (base : ℚ) (k : Nat) (h : 0 ≤ base) :
    0 ≤ integerPower base k := by
  unfold integerPower
  exact pow_nonneg h k

theorem phi9_power_quotient (k : Nat) :
    integerPower PHI9_Q k = (16 : ℚ) ^ k / (9 : ℚ) ^ k := by
  unfold integerPower PHI9_Q
  rw [div_pow]

-- ============================================================
-- 7. EXACT ROOT PREDICATE
-- ============================================================

theorem is_exact_root_16 :
    isExactRoot 4 2 16 := by
  unfold isExactRoot
  norm_num

theorem is_exact_root_27 :
    isExactRoot 3 3 27 := by
  unfold isExactRoot
  norm_num

theorem is_exact_root_phi9 :
    isExactRoot PHI9_Q 2 PI9_Q := by
  unfold isExactRoot PHI9_Q PI9_Q
  norm_num

end CanonBase9.CanonicalRoots

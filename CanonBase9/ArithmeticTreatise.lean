import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.ArithmeticTreatise

-- ============================================================
-- 1. FUNDAMENTAL CONSTANTS IN Q
-- ============================================================

def PI9_Q : ℚ := 256 / 81
def PHI9_Q : ℚ := 16 / 9
def T9_Q : ℚ := 1 / 3
def CS9_Q : ℚ := 342

theorem rel_pi9_phi9 :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem closure_unit_9_and_cs9 :
    ((9 : ℚ) * 1 = 9) ∧ CS9_Q = 342 := by
  unfold CS9_Q
  norm_num

-- ============================================================
-- 2. DIGITS AND POSITIONAL REPRESENTATION IN BASE 9
-- ============================================================

def validBase9Digit (d : ℤ) : Prop :=
  0 ≤ d ∧ d ≤ 8

def validNatDigit (d : ℕ) : Bool :=
  d < 9

/-- Positional evaluation of a list of digits in base 9 (most significant first). -/
def evalBase9 : List ℕ → ℕ
  | []      => 0
  | d :: ds => ds.foldl (fun acc x => acc * 9 + x) d

def expandBase9ThreeDigits (c2 c1 c0 : ℤ) : ℤ :=
  c2 * (9 ^ 2) + c1 * 9 + c0

theorem expansion_123_base9_is_102 :
    expandBase9ThreeDigits 1 2 3 = 102 := by
  unfold expandBase9ThreeDigits
  norm_num

theorem expansion_456_base9_is_375 :
    expandBase9ThreeDigits 4 5 6 = 375 := by
  unfold expandBase9ThreeDigits
  norm_num

-- ============================================================
-- 3. VERIFIED POSITIONAL OPERATIONS (ADD, SUB, PROD, DIV)
-- ============================================================

theorem sum_123_and_456_base9_in_base10 :
    expandBase9ThreeDigits 1 2 3 + expandBase9ThreeDigits 4 5 6 =
      expandBase9ThreeDigits 5 8 0 := by
  unfold expandBase9ThreeDigits
  norm_num

theorem diff_456_minus_123_base9 :
    expandBase9ThreeDigits 4 5 6 - expandBase9ThreeDigits 1 2 3 =
      expandBase9ThreeDigits 3 3 3 := by
  unfold expandBase9ThreeDigits
  norm_num

/-- Verified multiplication example: 123₉ × 456₉ = 57420₉ (38250 in base 10). -/
theorem mult_123_by_456_base9 :
    evalBase9 [1, 2, 3] * evalBase9 [4, 5, 6] = evalBase9 [5, 7, 4, 2, 0] := by
  decide

/-- Euclidean division in base 9: 456₉ = 3 × 123₉ + 76₉ (375 = 3 × 102 + 69). -/
theorem euclidean_div_456_by_123_base9 :
    evalBase9 [4, 5, 6] = 3 * evalBase9 [1, 2, 3] + evalBase9 [7, 6] ∧
    evalBase9 [7, 6] < evalBase9 [1, 2, 3] := by
  decide

-- ============================================================
-- 4. DIGIT ADDITION AND MULTIPLICATION TABLES (BASE 9)
-- ============================================================

/-- Returns `(carry, units_digit)` of `a + b` in base 9. -/
def addDigits9 (a b : ℕ) : ℕ × ℕ :=
  ((a + b) / 9, (a + b) % 9)

/-- Returns `(carry, units_digit)` of `a * b` in base 9. -/
def multDigits9 (a b : ℕ) : ℕ × ℕ :=
  ((a * b) / 9, (a * b) % 9)

theorem add_table_critical_cases :
    addDigits9 4 4 = (0, 8) ∧
    addDigits9 4 5 = (1, 0) ∧
    addDigits9 8 8 = (1, 7) := by
  decide

theorem mult_table_critical_cases :
    multDigits9 2 5 = (1, 1) ∧
    multDigits9 4 5 = (2, 2) ∧
    multDigits9 6 2 = (1, 3) ∧
    multDigits9 6 6 = (4, 0) ∧
    multDigits9 7 7 = (5, 4) ∧
    multDigits9 8 7 = (6, 2) ∧
    multDigits9 8 8 = (7, 1) := by
  decide

-- ============================================================
-- 5. ALGEBRAIC CONSTRUCTION OF Z₉, Q₉, PROPERTIES, AND DIGITAL ROOT
-- ============================================================

/-- Equivalence relation on N₉ × N₉ defining Z₉: (a, b) ~ (c, d) ↔ a + d = b + c. -/
def equivZ9 (p q : ℕ × ℕ) : Prop :=
  p.1 + q.2 = p.2 + q.1

/-- Equivalence relation on Z₉ × (Z₉ \ {0}) defining Q₉: (a, b) ~ (c, d) ↔ a * d = b * c. -/
def equivQ9 (p q : ℤ × ℤ) : Prop :=
  p.1 * q.2 = p.2 * q.1

theorem equivZ9_reflexive (p : ℕ × ℕ) : equivZ9 p p := by
  unfold equivZ9
  omega

theorem equivQ9_reflexive (p : ℤ × ℤ) : equivQ9 p p := by
  unfold equivQ9
  ring

def digitalRootMod8 (a : ℤ) : ℤ :=
  a % 8

theorem digital_root_9_is_1 :
    digitalRootMod8 9 = 1 := by
  decide

theorem closure_and_distributivity_q (a b c : ℚ) :
    a * (b + c) = a * b + a * c ∧ a + b = b + a ∧ a - a = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

theorem multiplicative_inverse_q (b : ℚ) (hb : b ≠ 0) :
    b * b⁻¹ = 1 := by
  field_simp [hb]

end CanonBase9.ArithmeticTreatise

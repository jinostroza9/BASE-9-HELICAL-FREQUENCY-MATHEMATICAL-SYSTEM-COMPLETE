import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import CanonBase9.Number

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `Operations` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Construction `fromIntegerPower9`.
- `multiply` (= `mulH9`), `add` (addition of exponents), `subtract` (= `divH9`),
  `divide` (= `divH9`).
- Properties of commutativity, associativity, identity, and relation between
  `subtract` and `divide`.
- Everything over `H9` (exponents in ℤ^5), without floats, without `sqrt`, without real `sin`/`cos`.
-/

namespace CanonBase9.Operations

open CanonBase9.Number

-- ============================================================
-- 1. ORIGINAL FUNCTIONS
-- ============================================================

def fromIntegerPower9 (n : ℤ) : H9 :=
  ⟨n, 0, 0, 0, 0⟩

def multiply (x y : H9) : H9 :=
  mulH9 x y

def add (x y : H9) : H9 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩

def subtract (x y : H9) : H9 :=
  divH9 x y

def divide (x y : H9) : H9 :=
  divH9 x y

-- ============================================================
-- 2. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem multiply_commutative (x y : H9) :
    multiply x y = multiply y x := by
  cases x
  cases y
  unfold multiply mulH9
  simp [add_comm]

theorem subtract_identity (x : H9) :
    subtract x x = one := by
  exact divH9_same x

theorem divide_equivalent_to_subtract (x y : H9) :
    divide x y = subtract x y := by
  rfl

theorem add_commutative (x y : H9) :
    add x y = add y x := by
  cases x
  cases y
  unfold add
  simp [add_comm]

-- ============================================================
-- 3. EXTENSIONS: fromIntegerPower9
-- ============================================================

theorem from_zero_is_one :
    fromIntegerPower9 0 = one := by
  unfold fromIntegerPower9
  rfl

theorem from_one :
    fromIntegerPower9 1 = ⟨1, 0, 0, 0, 0⟩ := by
  unfold fromIntegerPower9
  rfl

theorem from_integers_components (n : ℤ) :
    (fromIntegerPower9 n).b = 0 ∧
    (fromIntegerPower9 n).c = 0 ∧
    (fromIntegerPower9 n).d = 0 ∧
    (fromIntegerPower9 n).e = 0 := by
  unfold fromIntegerPower9
  simp

-- ============================================================
-- 4. EXTENSIONS: multiply
-- ============================================================

theorem multiply_one_right (x : H9) :
    multiply x one = x := by
  cases x
  unfold multiply mulH9
  simp [one]

theorem multiply_one_left (x : H9) :
    multiply one x = x := by
  cases x
  unfold multiply mulH9
  simp [one]

theorem multiply_associative (x y z : H9) :
    multiply (multiply x y) z = multiply x (multiply y z) := by
  cases x
  cases y
  cases z
  unfold multiply mulH9
  simp [add_assoc]

-- ============================================================
-- 5. EXTENSIONS: add
-- ============================================================

theorem add_associative (x y z : H9) :
    add (add x y) z = add x (add y z) := by
  cases x
  cases y
  cases z
  unfold add
  simp [add_assoc]

theorem add_one_right (x : H9) :
    add x one = x := by
  cases x
  unfold add
  simp [one]

theorem add_one_left (x : H9) :
    add one x = x := by
  cases x
  unfold add
  simp [one]

-- ============================================================
-- 6. EXTENSIONS: subtract and divide
-- ============================================================

theorem divide_one_right (x : H9) :
    divide x one = x := by
  cases x
  unfold divide divH9
  simp [one]

theorem subtract_one_right (x : H9) :
    subtract x one = x := by
  cases x
  unfold subtract divH9
  simp [one]

theorem divide_identity (x : H9) :
    divide x x = one := by
  exact divH9_same x

-- ============================================================
-- 7. EXTENSIONS: relation multiply / add / fromIntegerPower9
-- ============================================================

theorem multiply_from_integers (m n : ℤ) :
    multiply (fromIntegerPower9 m) (fromIntegerPower9 n)
      = fromIntegerPower9 (m + n) := by
  unfold multiply mulH9 fromIntegerPower9
  simp

end CanonBase9.Operations

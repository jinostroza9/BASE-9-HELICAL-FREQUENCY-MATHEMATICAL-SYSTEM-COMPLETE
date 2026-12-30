import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Unified module `HelicalAlgebra` of the Canon Base 9 framework in exact arithmetic (`ℚ` and `ℤ`).
Canonical helical representation:
  x = 9^a · (φ₉)^b · (π₉)^c · (T₉)^d · (n₀₉)^e
with:
  φ₉  = 16 / 9
  π₉  = 256 / 81 = (φ₉)²
  T₉  = 1 / 3
  n₀₉ = 9 / 10
-/

namespace CanonBase9.HelicalAlgebra

-- ============================================================
-- 1. EXACT CONSTANTS IN Q
-- ============================================================

def BASE_9 : ℚ := 9
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def T9_Q : ℚ := 1 / 3
def N09_Q : ℚ := 9 / 10

def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def CS9_Q : ℚ := 342
def ROT_FACTOR_9 : ℚ := 9 / 8
def OMEGA9_SQ : ℚ := 80 / 81

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem relation_theta9_u9 :
    THETA9_Q = 9 * U9_Q := by
  unfold THETA9_Q U9_Q
  norm_num

-- ============================================================
-- 2. HELICAL NUMBER AND EXPONENT OPERATIONS IN Z⁵
-- ============================================================

structure HelicalNumber where
  a : ℤ := 0
  b : ℤ := 0
  c : ℤ := 0
  d : ℤ := 0
  e : ℤ := 0
  deriving DecidableEq, Repr

def helicalOne : HelicalNumber :=
  ⟨0, 0, 0, 0, 0⟩

def mulHelical (x y : HelicalNumber) : HelicalNumber :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩

def invHelical (x : HelicalNumber) : HelicalNumber :=
  ⟨-x.a, -x.b, -x.c, -x.d, -x.e⟩

def divHelical (x y : HelicalNumber) : HelicalNumber :=
  mulHelical x (invHelical y)

def powHelical (x : HelicalNumber) (n : ℤ) : HelicalNumber :=
  ⟨x.a * n, x.b * n, x.c * n, x.d * n, x.e * n⟩

infixl:70 " ⊗ " => mulHelical
infixl:70 " ⊙ " => divHelical

def powQInt (q : ℚ) (k : ℤ) : ℚ :=
  if k ≥ 0 then q ^ k.toNat else (q⁻¹) ^ (-k).toNat

/-- Exact rational value associated with `x : HelicalNumber`. -/
def helicalValue (x : HelicalNumber) : ℚ :=
  powQInt BASE_9 x.a *
  powQInt PHI9_Q x.b *
  powQInt PI9_Q x.c *
  powQInt T9_Q x.d *
  powQInt N09_Q x.e

def phi9Helical : HelicalNumber := ⟨0, 1, 0, 0, 0⟩
def pi9Helical : HelicalNumber := ⟨0, 0, 1, 0, 0⟩
def t9Helical : HelicalNumber := ⟨0, 0, 0, 1, 0⟩
def n09Helical : HelicalNumber := ⟨0, 0, 0, 0, 1⟩

theorem helical_one_value :
    helicalValue helicalOne = 1 := by
  simp [helicalValue, helicalOne, powQInt]

theorem phi9_helical_value :
    helicalValue phi9Helical = 16 / 9 := by
  simp [helicalValue, phi9Helical, PHI9_Q, powQInt]

theorem mul_helical_commutative (x y : HelicalNumber) :
    x ⊗ y = y ⊗ x := by
  rcases x with ⟨ax, bx, cx, dx, ex⟩
  rcases y with ⟨ay, by_, cy, dy, ey⟩
  simp [mulHelical, add_comm]

theorem mul_helical_associative (x y z : HelicalNumber) :
    (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z) := by
  rcases x with ⟨ax, bx, cx, dx, ex⟩
  rcases y with ⟨ay, by_, cy, dy, ey⟩
  rcases z with ⟨az, bz, cz, dz, ez⟩
  simp [mulHelical, add_assoc]

theorem mul_helical_right_one (x : HelicalNumber) :
    x ⊗ helicalOne = x := by
  rcases x with ⟨a, b, c, d, e⟩
  simp [mulHelical, helicalOne]

theorem inv_helical_involutive (x : HelicalNumber) :
    invHelical (invHelical x) = x := by
  rcases x with ⟨a, b, c, d, e⟩
  simp [invHelical]

theorem div_inverse_mul (x y : HelicalNumber) :
    (x ⊗ y) ⊙ y = x := by
  rcases x with ⟨ax, bx, cx, dx, ex⟩
  rcases y with ⟨ay, by_, cy, dy, ey⟩
  simp [divHelical, mulHelical, invHelical, add_assoc]

-- ============================================================
-- 3. EXACT MATRIX FORMULATION IN Q (36° ANGLES)
-- ============================================================

structure Matrix2Q where
  m00 : ℚ
  m01 : ℚ
  m10 : ℚ
  m11 : ℚ
  deriving DecidableEq, Repr

def mulMatrix2Q (A B : Matrix2Q) : Matrix2Q :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def scaleMatrix2Q (k : ℚ) (A : Matrix2Q) : Matrix2Q :=
  ⟨k * A.m00, k * A.m01, k * A.m10, k * A.m11⟩

/-- Exact helical rotation base matrix for `(c9, s9)` with factor `9/8`. -/
def exactRotationMatrix (c9 s9 : ℚ) : Matrix2Q :=
  ⟨c9, -s9 * ROT_FACTOR_9, s9, c9⟩

/-- Exact example at θ = 36° with cos₉(36°) = 8/9 and sin₉(36°) = 4/9:
    entry (0,1) = -(4/9) * (9/8) = -1/2. -/
def matrixPhi9_36 : Matrix2Q :=
  exactRotationMatrix (8 / 9) (4 / 9)

theorem matrix_phi9_36_entries :
    matrixPhi9_36 = ⟨8 / 9, -1 / 2, 4 / 9, 8 / 9⟩ := by
  simp [matrixPhi9_36, exactRotationMatrix, ROT_FACTOR_9]
  norm_num

-- ============================================================
-- 4. ALGEBRAIC LOOP RELATION (WITHOUT TRANSCENDENTALS)
-- ============================================================

def loopDiffEqAH9 (y : ℚ) : ℚ :=
  -OMEGA9_SQ * y

theorem loop_ode_ah9_at_zero :
    loopDiffEqAH9 0 = 0 := by
  simp [loopDiffEqAH9]

theorem loop_ode_ah9_linearity (k y : ℚ) :
    loopDiffEqAH9 (k * y) = k * loopDiffEqAH9 y := by
  simp [loopDiffEqAH9]
  ring

end CanonBase9.HelicalAlgebra
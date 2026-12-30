import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`Trigonometry` module of the Canon Base 9 framework in exact arithmetic.

Verified contents:
- Angular constants: `Θ₉ = 324`, `u₉ = 36`, `π₉ = 256/81`, `φ₉ = 16/9`,
  radian `rad₉ = 6561/64`, rotation factor `9/8`, `ω₉² = 80/81`.
- Exact tables for `sin₉`, `cos₉`, `tan₉` on the 36° lattice.
- Reciprocals `sec₉`, `csc₉`.
- Helical Pythagorean identity: `80/81`, `32/81`, `64/81`.
- Periodicity 324.
- Finite differences of `sin₉` and `cos₉` (discrete derivative).
- Helical multiplicative quotient (discrete derivative of the spiral).

Without `Real`, without `Float`, without `ln`.
-/

namespace CanonBase9.Trigonometry

-- ============================================================
-- 1. FUNDAMENTAL CONSTANTS IN ℚ
-- ============================================================

def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def PI9_Q : ℚ := 256 / 81
def PHI9_Q : ℚ := 16 / 9
def RAD9_Q : ℚ := 6561 / 64
def ROT_FACTOR_9 : ℚ := 9 / 8
def OMEGA9_SQ_Q : ℚ := 80 / 81

theorem pi9_is_phi9_squared : PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem rad9_exact_definition :
    THETA9_Q / PI9_Q = RAD9_Q := by
  unfold THETA9_Q PI9_Q RAD9_Q
  norm_num

-- ============================================================
-- 2. EXACT TABLES ON THE 36° LATTICE
-- ============================================================

def sin9Table (deg : Int) : ℚ :=
  match deg % 324 with
  | 0   => 0
  | 36  => 4 / 9
  | 72  => 8 / 9
  | 108 => 4 / 9
  | 144 => 0
  | 180 => -8 / 9
  | 216 => -4 / 9
  | 252 => -4 / 9
  | 288 => 8 / 9
  | _   => 0

def cos9Table (deg : Int) : ℚ :=
  match deg % 324 with
  | 0   => 8 / 9
  | 36  => 8 / 9
  | 72  => 4 / 9
  | 108 => -4 / 9
  | 144 => -8 / 9
  | 180 => -4 / 9
  | 216 => 4 / 9
  | 252 => -8 / 9
  | 288 => 4 / 9
  | _   => 8 / 9

def tan9Table (deg : Int) : ℚ :=
  match deg % 324 with
  | 0   => 0
  | 36  => 1 / 2
  | 72  => 2
  | 108 => -1
  | 144 => 0
  | 180 => 2
  | 216 => -1
  | 252 => 1 / 2
  | 288 => 2
  | _   => 0

def sec9Value (c : ℚ) : ℚ := 1 / c
def csc9Value (s : ℚ) : ℚ := 1 / s

def trigModulusSq (s c : ℚ) : ℚ := s * s + c * c

-- ============================================================
-- 3. BASIC VERIFICATIONS
-- ============================================================

theorem sin9_36_degrees : sin9Table 36 = 4 / 9 := by
  simp [sin9Table]

theorem cos9_36_degrees : cos9Table 36 = 8 / 9 := by
  simp [cos9Table]

theorem sin9_72_degrees : sin9Table 72 = 8 / 9 := by
  simp [sin9Table]

theorem cos9_72_degrees : cos9Table 72 = 4 / 9 := by
  simp [cos9Table]

theorem tan9_36_degrees : tan9Table 36 = 1 / 2 := by
  simp [tan9Table]

theorem pythagorean_identity_36_degrees :
    trigModulusSq (sin9Table 36) (cos9Table 36) = 80 / 81 := by
  unfold trigModulusSq
  simp [sin9Table, cos9Table]
  norm_num

theorem pythagorean_identity_108_degrees :
    trigModulusSq (sin9Table 108) (cos9Table 108) = 32 / 81 := by
  unfold trigModulusSq
  simp [sin9Table, cos9Table]
  norm_num

theorem pole_modulus_sq_0_degrees :
    trigModulusSq (sin9Table 0) (cos9Table 0) = 64 / 81 := by
  unfold trigModulusSq
  simp [sin9Table, cos9Table]
  norm_num

theorem sin9_periodic_324 :
    sin9Table (36 + 324) = sin9Table 36 := by
  simp [sin9Table]

theorem cos9_periodic_324 :
    cos9Table (36 + 324) = cos9Table 36 := by
  simp [cos9Table]

-- ============================================================
-- 4. FINITE DIFFERENCES (DISCRETE DERIVATIVE)
-- ============================================================

def deltaSin9 (theta : Int) : ℚ :=
  sin9Table (theta + 36) - sin9Table theta

def deltaCos9 (theta : Int) : ℚ :=
  cos9Table (theta + 36) - cos9Table theta

theorem deltaSin9_0 : deltaSin9 0 = 4 / 9 := by
  unfold deltaSin9 sin9Table
  norm_num

theorem deltaSin9_36 : deltaSin9 36 = 4 / 9 := by
  unfold deltaSin9 sin9Table
  norm_num

theorem deltaCos9_0 : deltaCos9 0 = 0 := by
  unfold deltaCos9 cos9Table
  norm_num

theorem deltaCos9_36 : deltaCos9 36 = -4 / 9 := by
  unfold deltaCos9 cos9Table
  norm_num

-- ============================================================
-- 5. MULTIPLICATIVE QUOTIENT (DISCRETE DERIVATIVE OF THE SPIRAL)
-- ============================================================

def helicalQuotient (f_next f_curr : ℚ) : ℚ :=
  f_next / f_curr

theorem constant_quotient (C : ℚ) (hC : C ≠ 0) :
    helicalQuotient C C = 1 := by
  unfold helicalQuotient
  exact div_self hC

theorem spiral_quotient (r0 : ℚ) (hr0 : r0 ≠ 0) (k : Nat) :
    helicalQuotient (r0 * PHI9_Q ^ (k + 1)) (r0 * PHI9_Q ^ k) = PHI9_Q := by
  unfold helicalQuotient PHI9_Q
  have hphi : (16 / 9 : ℚ) ≠ 0 := by norm_num
  rw [pow_succ]
  field_simp [hr0, hphi]

-- ============================================================
-- 6. GENERAL PYTHAGOREAN IDENTITY ON THE LATTICE
-- ============================================================

theorem lattice_modulus_sq (theta : Int)
    (h : theta % 324 = 0 ∨ theta % 324 = 36 ∨ theta % 324 = 72 ∨
         theta % 324 = 108 ∨ theta % 324 = 144 ∨ theta % 324 = 180 ∨
         theta % 324 = 216 ∨ theta % 324 = 252 ∨ theta % 324 = 288) :
    trigModulusSq (sin9Table theta) (cos9Table theta) = 80 / 81 ∨
    trigModulusSq (sin9Table theta) (cos9Table theta) = 32 / 81 ∨
    trigModulusSq (sin9Table theta) (cos9Table theta) = 64 / 81 := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
  · unfold trigModulusSq
    simp only [sin9Table, cos9Table]
    rw [h]
    norm_num

end CanonBase9.Trigonometry

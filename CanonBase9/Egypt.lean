import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`Egypt` module (Helical Egyptian Mathematics MEH9) of the Canon Base 9 framework
in exact arithmetic over `ℚ`.
Formalizes problems from the Rhind, Moscow, Berlin, Kahun, Turin, and Reisner papyri.
-/

namespace CanonBase9.Egypt

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

-- ============================================================
-- 1. RHIND PAPYRUS
-- ============================================================

/-- Rhind 50: side after reducing the diameter by 1/9. -/
def sideRhind50 (diameter : ℚ) : ℚ :=
  diameter * (8 / 9)

/-- Rhind 50: area by Egyptian quadrature (8/9 * d)^2. -/
def quadratureAreaRhind50 (diameter : ℚ) : ℚ :=
  (sideRhind50 diameter) ^ 2

/-- Rhind 50: exact circular area in Base 9 using π₉ = 256/81. -/
def circleAreaBase9 (diameter : ℚ) : ℚ :=
  PI9_Q * ((diameter / 2) ^ 2)

/-- Rhind 41: volume of a cylindrical granary. -/
def granaryVolumeRhind41 (diameter height : ℚ) : ℚ :=
  quadratureAreaRhind50 diameter * height

/-- Rhind 48: ratio between circle area and area of square with side equal to diameter. -/
def circleSquareRatioRhind48 (diameter squareSide : ℚ) : ℚ :=
  circleAreaBase9 diameter / (squareSide ^ 2)

/-- Rhind 56: slope (seqed) as exact quotient between half-base and height. -/
def seqedRhind56 (halfBase height : ℚ) : ℚ :=
  halfBase / height

/-- Rhind 24: 'Aha' equation with one-seventh part (x + x/7 = total). -/
def ahaFactorRhind24 : ℚ :=
  1 + (1 / 7)

def ahaSolutionRhind24 (total : ℚ) : ℚ :=
  total / ahaFactorRhind24

/-- Rhind 31-34: factor of the 'Aha' equation (1 + 2/3 + 1/2 + 1/7). -/
def ahaFactorRhind31 : ℚ :=
  1 + (2 / 3) + (1 / 2) + (1 / 7)

/-- Rhind 31-34: exact solution x = total / factor. -/
def ahaSolutionRhind31 (total : ℚ) : ℚ :=
  total / ahaFactorRhind31

/-- Rhind 40: initial term a and difference d to divide `total` loaves among 5 men. -/
def firstTermRhind40 (total : ℚ) : ℚ :=
  total / 60

def differenceRhind40 (total : ℚ) : ℚ :=
  (11 / 2) * firstTermRhind40 total

def shareRhind40 (total : ℚ) (i : ℕ) : ℚ :=
  firstTermRhind40 total + (i : ℚ) * differenceRhind40 total

/-- Rhind 79: sum of the first 5 terms of the geometric progression with ratio 7. -/
def geometricSumRhind79 : ℚ :=
  1 + 7 + 49 + 343 + 2401

-- ============================================================
-- 2. MOSCOW PAPYRUS
-- ============================================================

/-- Moscow 14: volume of a truncated pyramid (frustum) with bases a, b and height h. -/
def frustumVolumeMoscow14 (a b h : ℚ) : ℚ :=
  (h / 3) * (a ^ 2 + a * b + b ^ 2)

/-- Moscow 10: basket area using π₉ / 2 = 128/81. -/
def basketAreaMoscow10 (diameter : ℚ) : ℚ :=
  (PI9_Q / 2) * (diameter ^ 2)

/-- Moscow 6: area of a rectangle with sides in ℚ. -/
def rectangleAreaMoscow6 (x y : ℚ) : ℚ :=
  x * y

-- ============================================================
-- 3. BERLIN PAPYRUS
-- ============================================================

/-- Berlin 1: linear equation x + x/2 + x/4 = total. -/
def factorBerlin1 : ℚ :=
  1 + (1 / 2) + (1 / 4)

def solutionBerlin1 (total : ℚ) : ℚ :=
  total / factorBerlin1

/-- Berlin (Two Squares): solution x = 6, y = 8 for x = (3/4)y and x^2 + y^2 = 100. -/
def sumOfSquaresBerlin (x y : ℚ) : ℚ :=
  x ^ 2 + y ^ 2

-- ============================================================
-- 4. KAHUN, TURIN, AND REISNER PAPYRI
-- ============================================================

/-- Kahun 1: area of a triangle with base b and height h. -/
def triangleAreaKahun (b h : ℚ) : ℚ :=
  (1 / 2) * b * h

/-- Kahun 2/n table: exact unit decompositions for n = 5, 7, 11. -/
def sumKahunTwoFifths : ℚ :=
  (1 / 3) + (1 / 15)

def sumKahunTwoSevenths : ℚ :=
  (1 / 4) + (1 / 28)

def sumKahunTwoElevenths : ℚ :=
  (1 / 6) + (1 / 66)

/-- Kahun / Turin: unit decomposition of 2/9 = 1/6 + 1/18. -/
def egyptianTwoNinthsSum : ℚ :=
  (1 / 6) + (1 / 18)

/-- Reisner 1: Egyptian decomposition of 39/10 = 3 + 1/2 + 1/3 + 1/15. -/
def sumReisner39Over10 : ℚ :=
  3 + (1 / 2) + (1 / 3) + (1 / 15)

-- ============================================================
-- FORMALIZED AND VERIFIED THEOREMS
-- ============================================================

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem rhind_50_exact_quadrature (d : ℚ) :
    quadratureAreaRhind50 d = circleAreaBase9 d := by
  unfold quadratureAreaRhind50 sideRhind50 circleAreaBase9 PI9_Q
  ring

theorem rhind_50_diameter_9 :
    quadratureAreaRhind50 9 = 64 ∧ circleAreaBase9 9 = 64 := by
  unfold quadratureAreaRhind50 sideRhind50 circleAreaBase9 PI9_Q
  norm_num

theorem rhind_41_granary_9_10 :
    granaryVolumeRhind41 9 10 = 640 := by
  unfold granaryVolumeRhind41 quadratureAreaRhind50 sideRhind50
  norm_num

theorem rhind_48_ratio_9 :
    circleSquareRatioRhind48 9 9 = 64 / 81 := by
  unfold circleSquareRatioRhind48 circleAreaBase9 PI9_Q
  norm_num

theorem rhind_56_canonical_seqed :
    seqedRhind56 (9 / 2) 9 = 1 / 2 ∧ seqedRhind56 180 THETA9_Q = 5 / 9 := by
  unfold seqedRhind56 THETA9_Q
  norm_num

theorem rhind_24_factor_and_solution_19 :
    ahaFactorRhind24 = 8 / 7 ∧ ahaSolutionRhind24 19 = 133 / 8 := by
  unfold ahaSolutionRhind24 ahaFactorRhind24
  norm_num

theorem rhind_31_34_factor_and_solution :
    ahaFactorRhind31 = 97 / 42 ∧ ahaSolutionRhind31 33 = 1386 / 97 := by
  unfold ahaSolutionRhind31 ahaFactorRhind31
  norm_num

theorem rhind_31_34_verification (total : ℚ) :
    ahaSolutionRhind31 total * ahaFactorRhind31 = total := by
  unfold ahaSolutionRhind31 ahaFactorRhind31
  norm_num

theorem rhind_40_parameters_100 :
    firstTermRhind40 100 = 5 / 3 ∧ differenceRhind40 100 = 55 / 6 := by
  unfold differenceRhind40 firstTermRhind40
  norm_num

theorem rhind_40_sum_and_ratio_100 :
    (shareRhind40 100 0 + shareRhind40 100 1 + shareRhind40 100 2 +
      shareRhind40 100 3 + shareRhind40 100 4 = 100) ∧
    (shareRhind40 100 2 + shareRhind40 100 3 + shareRhind40 100 4 =
      7 * (shareRhind40 100 0 + shareRhind40 100 1)) := by
  unfold shareRhind40 differenceRhind40 firstTermRhind40
  norm_num

theorem rhind_79_sum_2801 :
    geometricSumRhind79 = 2801 := by
  unfold geometricSumRhind79
  norm_num

theorem moscow_14_volume_56 :
    frustumVolumeMoscow14 4 2 6 = 56 := by
  unfold frustumVolumeMoscow14
  norm_num

theorem moscow_10_basket_32 :
    PI9_Q / 2 = 128 / 81 ∧ basketAreaMoscow10 (9 / 2) = 32 := by
  unfold basketAreaMoscow10 PI9_Q
  norm_num

theorem moscow_6_canonical_rectangle :
    rectangleAreaMoscow6 3 (27 / 4) = 81 / 4 := by
  unfold rectangleAreaMoscow6
  norm_num

theorem berlin_1_factor_and_solution_9 :
    factorBerlin1 = 7 / 4 ∧ solutionBerlin1 9 = 36 / 7 := by
  unfold solutionBerlin1 factorBerlin1
  norm_num

theorem berlin_two_squares_6_8 :
    (6 : ℚ) = (3 / 4) * 8 ∧ sumOfSquaresBerlin 6 8 = 100 := by
  unfold sumOfSquaresBerlin
  norm_num

theorem kahun_triangle_9_9 :
    triangleAreaKahun 9 9 = 81 / 2 := by
  unfold triangleAreaKahun
  norm_num

theorem kahun_table_2_over_n :
    sumKahunTwoFifths = 2 / 5 ∧
    sumKahunTwoSevenths = 2 / 7 ∧
    sumKahunTwoElevenths = 2 / 11 := by
  unfold sumKahunTwoFifths sumKahunTwoSevenths sumKahunTwoElevenths
  norm_num

theorem kahun_turin_two_ninths :
    egyptianTwoNinthsSum = 2 / 9 := by
  unfold egyptianTwoNinthsSum
  norm_num

theorem reisner_division_39_10 :
    sumReisner39Over10 = 39 / 10 := by
  unfold sumReisner39Over10
  norm_num

end CanonBase9.Egypt

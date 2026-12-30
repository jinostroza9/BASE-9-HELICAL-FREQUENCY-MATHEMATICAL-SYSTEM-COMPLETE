import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `StrengthOfMaterials` module of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.StrengthOfMaterials

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

-- ============================================================
-- 2. STRESS AND STRAIN
-- ============================================================

def stress (F A : ℚ) : ℚ :=
  F / A

def strain (deltaL L0 : ℚ) : ℚ :=
  deltaL / L0

theorem unit_stress (F : ℚ) :
    stress F 1 = F := by
  unfold stress
  norm_num

theorem zero_strain (L0 : ℚ) :
    strain 0 L0 = 0 := by
  unfold strain
  ring

-- ============================================================
-- 3. HOOKE'S LAW AND SHEAR MODULUS
-- ============================================================

def hookesLaw (sigma E : ℚ) : ℚ :=
  sigma / E

def shearModulus (E nu : ℚ) : ℚ :=
  E / (2 * (1 + nu))

theorem coherent_hooke (E epsilon : ℚ) (hE : E ≠ 0) :
    hookesLaw (E * epsilon) E = epsilon := by
  unfold hookesLaw
  field_simp [hE]

theorem shear_modulus_at_zero (E : ℚ) :
    shearModulus E 0 = E / 2 := by
  unfold shearModulus
  ring

-- ============================================================
-- 4. BENDING MOMENT
-- ============================================================

def bendingMomentPointLoad (F a L : ℚ) : ℚ :=
  (F * (L - a) / L) * a

theorem bending_moment_at_support (F L : ℚ) :
    bendingMomentPointLoad F 0 L = 0 := by
  unfold bendingMomentPointLoad
  ring

theorem symmetric_bending_moment_center (F L : ℚ) (hL : L ≠ 0) :
    bendingMomentPointLoad F (L / 2) L = F * L / 4 := by
  unfold bendingMomentPointLoad
  field_simp [hL]
  ring

-- ============================================================
-- 5. MOMENTS OF INERTIA
-- ============================================================

def polarMomentOfInertiaCircle (r : ℚ) : ℚ :=
  PI9_Q * r ^ 4 / 2

def momentOfInertiaRectangle (b h : ℚ) : ℚ :=
  b * h ^ 3 / 12

theorem zero_polar_moment :
    polarMomentOfInertiaCircle 0 = 0 := by
  unfold polarMomentOfInertiaCircle
  ring

theorem zero_rectangle_moment (b : ℚ) :
    momentOfInertiaRectangle b 0 = 0 := by
  unfold momentOfInertiaRectangle
  ring

-- ============================================================
-- 6. SQUARED STRESS INTENSITY FACTOR
-- ============================================================

def stressIntensityFactorSquared (sigma a Y : ℚ) : ℚ :=
  Y ^ 2 * sigma ^ 2 * PI9_Q * a

theorem fracture_without_crack (sigma Y : ℚ) :
    stressIntensityFactorSquared sigma 0 Y = 0 := by
  unfold stressIntensityFactorSquared
  ring

-- ============================================================
-- 7. ELASTIC STRAIN ENERGY
-- ============================================================

def strainEnergy (sigma epsilon : ℚ) : ℚ :=
  (1 / 2 : ℚ) * sigma * epsilon

theorem zero_strain_energy (sigma : ℚ) :
    strainEnergy sigma 0 = 0 := by
  unfold strainEnergy
  ring

-- ============================================================
-- 8. AXIAL AND FLEXURAL RIGIDITY
-- ============================================================

def axialRigidity (E A L : ℚ) : ℚ :=
  E * A / L

def flexuralRigidity (E I L : ℚ) : ℚ :=
  E * I / L ^ 3

theorem axial_rigidity_at_L_one (E A : ℚ) :
    axialRigidity E A 1 = E * A := by
  unfold axialRigidity
  norm_num

-- ============================================================
-- 9. EXACT THERMAL STRESS
-- ============================================================

def thermalStress (E alpha dT : ℚ) : ℚ :=
  E * alpha * dT

theorem zero_thermal_stress (E alpha : ℚ) :
    thermalStress E alpha 0 = 0 := by
  unfold thermalStress
  ring

-- ============================================================
-- 10. SQUARED BASQUIN FATIGUE
-- Integer exponent n : ℤ so that N ^ (2 * n) is valid in ℚ.
-- ============================================================

def basquinFatigueSquared (sigmaF : ℚ) (N : ℚ) (n : ℤ) : ℚ :=
  sigmaF ^ 2 * (N ^ (2 * n))

theorem fatigue_at_N_one (sigmaF : ℚ) (n : ℤ) :
    basquinFatigueSquared sigmaF 1 n = sigmaF ^ 2 := by
  unfold basquinFatigueSquared
  simp

-- ============================================================
-- 11. SQUARED EULER BUCKLING
-- ============================================================

def eulerBucklingLoadSquared (E I K L : ℚ) : ℚ :=
  (PI9_Q ^ 2) * (E ^ 2) * (I ^ 2) / (K ^ 2 * L ^ 2)

theorem buckling_at_L_one (E I K : ℚ) :
    eulerBucklingLoadSquared E I K 1 =
      (PI9_Q ^ 2) * (E ^ 2) * (I ^ 2) / K ^ 2 := by
  unfold eulerBucklingLoadSquared
  ring

-- ============================================================
-- 12. EXACT SAFETY FACTOR
-- ============================================================

def safetyFactor (sigmaAdm sigmaWork : ℚ) : ℚ :=
  sigmaAdm / sigmaWork

theorem safety_factor_one (sigma : ℚ) (h : sigma ≠ 0) :
    safetyFactor sigma sigma = 1 := by
  unfold safetyFactor
  field_simp [h]

end CanonBase9.StrengthOfMaterials

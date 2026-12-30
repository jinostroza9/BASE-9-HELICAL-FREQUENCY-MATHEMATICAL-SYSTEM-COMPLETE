import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
# Helical Metric and Geodesic System in Base 9 (SMH9)

Formalization in `ℚ` (`Rat`) of the canonical constants, projection operators
(`9/10`), Rhind Papyrus reduction (`8/9`), composite operator (`4/5`),
internal frequency `F0 = 81 / 2` (`40.5` as a Base 10 decimal reference), canonical
cubits (`648` and `405`), geodesic duality (`R9` and `R_domo`), general parametric
theorems, and order bounds in `ℚ`.
-/

namespace CanonBase9.MetricSystems

open Rat

/-- Canonical golden ratio in Base 9: `phi9 = 16 / 9`. -/
def phi9 : ℚ := (16 : ℚ) / 9

/-- Canonical circular constant in Base 9: `pi9 = 256 / 81`. -/
def pi9 : ℚ := (256 : ℚ) / 81

/-- Basic angular unit in Base 9: `u9 = 36`. -/
def u9 : ℚ := 36

/-- Number of sectors in Base 9: `sectors9 = 9`. -/
def sectors9 : ℚ := 9

/-- Full helical angle in Base 9: `theta9 = 324`. -/
def theta9 : ℚ := sectors9 * u9

/-- Internal frequency of the canon in `ℚ`: `F0 = 81 / 2` (`40.5` only as a Base 10 reference). -/
def F0 : ℚ := (81 : ℚ) / 2

/-- Projection operator Base 10 → Base 9: `opBase10to9 = 9 / 10`. -/
def opBase10to9 : ℚ := (9 : ℚ) / 10

/-- Reduction operator of the Rhind Papyrus (Ex. 50): `opRhind = 8 / 9`. -/
def opRhind : ℚ := (8 : ℚ) / 9

/-- Composite operator: `opComposite = (9 / 10) * (8 / 9) = 4 / 5`. -/
def opComposite : ℚ := opBase10to9 * opRhind

/-- Base 9 meter in meters: `1 * (9 / 10) = 9 / 10`. -/
def meterBase9M : ℚ := (1 : ℚ) * opBase10to9

/-- Base 9 meter in millimeters: `(9 / 10) * 1000 = 900`. -/
def meterBase9Mm : ℚ := meterBase9M * 1000

/-- Canonical long cubit in millimeters: `648`. -/
def longCubitMm : ℚ := 648

/-- Canonical short cubit in millimeters: `405`. -/
def shortCubitMm : ℚ := 405

/-- Fundamental divisor `81`. -/
def divisor81 : ℚ := 81

/-- Base 10 reference radius in kilometers: `6371`. -/
def rRef10Km : ℚ := 6371

/-- Spherical helical radius `R9 = rRef10Km * (9 / 10) = 57339 / 10`. -/
def r9SphericalKm : ℚ := rRef10Km * opBase10to9

/-- Dome radius `R_domo = R9 * (8 / 9) = 25484 / 5`. -/
def rDomeKm : ℚ := r9SphericalKm * opRhind

/-- Spherical circumference `C9 = 2 * pi9 * R9`. -/
def c9PerimeterKm : ℚ := 2 * pi9 * r9SphericalKm

/-- Ring / dome perimeter `P_ring = 2 * pi9 * R_domo`. -/
def pRingKm : ℚ := 2 * pi9 * rDomeKm

/-- Deduction of `pi9 = 256 / 81` from diameter `9` and reduction `8 / 9` (Rhind Ex. 50). -/
def deducePi9Rhind (diameter : ℚ := 9) : ℚ :=
  let radius := diameter / 2
  let squareSide := diameter * opRhind
  let squareArea := squareSide * squareSide
  squareArea / (radius * radius)

/-- Length scaled in `ℚ` from `F0 = 81 / 2` and a reference frequency `fRef`. -/
def lengthFromFrequencyQ (fRef : ℚ) (baseUnitM : ℚ := meterBase9M) : ℚ :=
  (F0 / fRef) * baseUnitM

/-- Mass scaled in `ℚ` from `F0 = 81 / 2`, base mass, and optional projection `9 / 10`. -/
def massFromFrequencyQ (fRef : ℚ) (baseMassKg : ℚ := 1)
    (applyProjection910 : Bool := false) : ℚ :=
  let effectiveBase := if applyProjection910 then baseMassKg * opBase10to9 else baseMassKg
  (F0 / fRef) * effectiveBase

/-! ## Identities on constants and base magnitudes -/

theorem theta9_eq_324 : theta9 = 324 := by
  unfold theta9 sectors9 u9
  norm_num

theorem phi9_sq_eq_pi9 : phi9 * phi9 = pi9 := by
  unfold phi9 pi9
  norm_num

theorem rhind_deduces_pi9 : deducePi9Rhind 9 = pi9 := by
  unfold deducePi9Rhind opRhind pi9
  norm_num

theorem op_composite_eq_4_5 : opComposite = (4 : ℚ) / 5 := by
  unfold opComposite opBase10to9 opRhind
  norm_num

theorem meter_base9_eq_9_10 : meterBase9M = (9 : ℚ) / 10 := by
  unfold meterBase9M opBase10to9
  norm_num

theorem meter_base9_mm_eq_900 : meterBase9Mm = 900 := by
  unfold meterBase9Mm meterBase9M opBase10to9
  norm_num

theorem cubits_ratio_8_5 : longCubitMm / shortCubitMm = (8 : ℚ) / 5 := by
  unfold longCubitMm shortCubitMm
  norm_num

theorem long_cubit_over_f0_eq_16 : longCubitMm / F0 = 16 := by
  unfold longCubitMm F0
  norm_num

theorem short_cubit_over_f0_eq_10 : shortCubitMm / F0 = 10 := by
  unfold shortCubitMm F0
  norm_num

theorem r9_spherical_eq_57339_10 : r9SphericalKm = (57339 : ℚ) / 10 := by
  unfold r9SphericalKm rRef10Km opBase10to9
  norm_num

theorem r_dome_eq_25484_5 : rDomeKm = (25484 : ℚ) / 5 := by
  unfold rDomeKm r9SphericalKm opRhind rRef10Km opBase10to9
  norm_num

theorem ratio_p_ring_c9_eq_8_9 : pRingKm / c9PerimeterKm = opRhind := by
  unfold pRingKm c9PerimeterKm rDomeKm r9SphericalKm opRhind pi9 rRef10Km opBase10to9
  norm_num

theorem length_f0_eq_meter_base9 : lengthFromFrequencyQ F0 = meterBase9M := by
  unfold lengthFromFrequencyQ F0 meterBase9M opBase10to9
  norm_num

theorem mass_f0_eq_1 : massFromFrequencyQ F0 1 false = 1 := by
  unfold massFromFrequencyQ F0
  norm_num

theorem mass_f0_projected_eq_9_10 : massFromFrequencyQ F0 1 true = (9 : ℚ) / 10 := by
  unfold massFromFrequencyQ F0 opBase10to9
  norm_num

/-! ## General parametric theorems in `ℚ` -/

/-- Exact composition of projection `9/10` and Rhind reduction `8/9` for any `x : ℚ`. -/
theorem op_composite_apply (x : ℚ) : (x * opBase10to9) * opRhind = x * opComposite := by
  unfold opComposite opBase10to9 opRhind
  ring

/-- The composite operator `4/5` is commutative with respect to the order of projection and reduction. -/
theorem op_composite_comm_apply (x : ℚ) :
    (x * opBase10to9) * opRhind = (x * opRhind) * opBase10to9 := by
  unfold opBase10to9 opRhind
  ring

/-- The ratio between the perimeter reduced by `8/9` and the base perimeter is `8/9`
for any radius `r ≠ 0` and any circular factor `c ≠ 0`. -/
theorem reduced_perimeter_ratio_general (c r : ℚ) (_hc : c ≠ 0) (_hr : r ≠ 0) :
    (c * (r * opRhind)) / (c * r) = opRhind := by
  unfold opRhind
  field_simp

/-- Doubling the reference frequency (`2 * fRef`) divides the scaled length by `2`. -/
theorem length_double_frequency (fRef uBase : ℚ) (hf : fRef ≠ 0) :
    lengthFromFrequencyQ (2 * fRef) uBase = lengthFromFrequencyQ fRef uBase / 2 := by
  unfold lengthFromFrequencyQ
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  field_simp [hf, h2]

/-- Linear scaling of length with respect to the base unit `uBase`. -/
theorem length_linear_unit (fRef u1 u2 k : ℚ) :
    lengthFromFrequencyQ fRef (u1 + k * u2) =
      lengthFromFrequencyQ fRef u1 + k * lengthFromFrequencyQ fRef u2 := by
  unfold lengthFromFrequencyQ
  ring

/-- Enabling `applyProjection910 = true` scales the resulting mass by exactly `9/10`. -/
theorem mass_projection_9_10_general (fRef mBase : ℚ) :
    massFromFrequencyQ fRef mBase true = massFromFrequencyQ fRef mBase false * opBase10to9 := by
  unfold massFromFrequencyQ
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Doubling the reference frequency (`2 * fRef`) divides the scaled mass by `2`. -/
theorem mass_double_frequency (fRef mBase : ℚ) (proj : Bool) (hf : fRef ≠ 0) :
    massFromFrequencyQ (2 * fRef) mBase proj = massFromFrequencyQ fRef mBase proj / 2 := by
  unfold massFromFrequencyQ
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  field_simp [hf, h2]

/-! ## Bounds and order relations in `ℚ` -/

theorem F0_pos : 0 < F0 := by
  unfold F0
  norm_num

theorem phi9_gt_one : 1 < phi9 := by
  unfold phi9
  norm_num

theorem pi9_gt_three : 3 < pi9 := by
  unfold pi9
  norm_num

theorem op_base10to9_pos_lt_one : 0 < opBase10to9 ∧ opBase10to9 < 1 := by
  unfold opBase10to9
  norm_num

theorem op_rhind_pos_lt_one : 0 < opRhind ∧ opRhind < 1 := by
  unfold opRhind
  norm_num

theorem op_composite_pos_lt_one : 0 < opComposite ∧ opComposite < 1 := by
  unfold opComposite opBase10to9 opRhind
  norm_num

theorem long_cubit_gt_short_cubit : shortCubitMm < longCubitMm := by
  unfold shortCubitMm longCubitMm
  norm_num

theorem r_dome_lt_r9_spherical : rDomeKm < r9SphericalKm := by
  unfold rDomeKm r9SphericalKm opRhind rRef10Km opBase10to9
  norm_num

end CanonBase9.MetricSystems

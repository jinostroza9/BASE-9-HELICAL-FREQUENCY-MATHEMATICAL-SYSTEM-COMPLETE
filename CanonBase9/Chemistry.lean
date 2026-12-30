import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
Expanded `Chemistry` module of the Canon Base 9 framework in exact arithmetic.

Covers:
- Canonical constants: R_9, K_B_9, N_A_9, E_9_Q, E_ION_H_9, PH_NEUTRAL_9,
  U9_Q, THETA9_Q, PHI9_Q, T9_Q.
- Atomic level energy and concrete cases.
- Squared covalent bond energy.
- Helical bond length.
- Helical bond angle and cases 4, 9, 3, 2.
- Gibbs free energy and boundary cases.
- pH from pOH and cases 0, 9/2, 9.
- First- and second-order half-life.
- Coherence among constants: R_9=K_B_9, N_A_9=E_9_Q^2,
  PH_NEUTRAL_9*2=E_9_Q, E_ION_H_9=(68/5)*(81/256).
- Everything in ℚ and ℕ, without floats, without `sqrt`, without `ln`.
-/

namespace CanonBase9.Chemistry

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def R_9 : ℚ := 81 / 16
def K_B_9 : ℚ := 81 / 16
def N_A_9 : ℚ := 81
def E_9_Q : ℚ := 9
def E_ION_H_9 : ℚ := (68 / 5) * (81 / 256)
def PH_NEUTRAL_9 : ℚ := 9 / 2
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324
def PHI9_Q : ℚ := 16 / 9
def T9_Q : ℚ := 1 / 3

-- ============================================================
-- 2. ORIGINAL FUNCTIONS
-- ============================================================

def atomicLevelEnergy (n Z : ℚ) : ℚ :=
  -(68 / 5) * ((Z ^ 2) / (n ^ 2)) * (81 / 256)

def covalentBondEnergySquared (eA eB : ℚ) : ℚ :=
  eA * eB

def bondLength (r0 : ℚ) (k : Nat) : ℚ :=
  r0 * (PHI9_Q ^ k)

def helicalBondAngle (nPairs : ℚ) : ℚ :=
  THETA9_Q / nPairs

def gibbsFreeEnergy (H T S : ℚ) : ℚ :=
  H - T * S

def phFromPoh (pOH : ℚ) : ℚ :=
  9 - pOH

def firstOrderHalfLife (k : ℚ) : ℚ :=
  T9_Q / k

def secondOrderHalfLife (k A0 : ℚ) : ℚ :=
  1 / (k * A0)

-- ============================================================
-- 3. VERIFIED ORIGINAL THEOREMS
-- ============================================================

theorem hydrogen_ionization_value :
    E_ION_H_9 = 1377 / 320 := by
  unfold E_ION_H_9
  norm_num

theorem covalent_bond_commutative (eA eB : ℚ) :
    covalentBondEnergySquared eA eB = covalentBondEnergySquared eB eA := by
  unfold covalentBondEnergySquared
  ring

theorem gibbs_at_equilibrium (H T S : ℚ) (h : H = T * S) :
    gibbsFreeEnergy H T S = 0 := by
  unfold gibbsFreeEnergy
  linarith

theorem ph_poh_sum_nine (pOH : ℚ) :
    phFromPoh pOH + pOH = 9 := by
  unfold phFromPoh
  ring

theorem tetrahedral_angle_is_81 :
    helicalBondAngle 4 = 81 := by
  unfold helicalBondAngle THETA9_Q
  norm_num

-- ============================================================
-- 4. EXTENSIONS: ATOMIC LEVEL ENERGY
-- ============================================================

theorem hydrogen_level_energy_n1 :
    atomicLevelEnergy 1 1 = -(1377 / 320) := by
  unfold atomicLevelEnergy
  norm_num

theorem hydrogen_level_energy_n2 :
    atomicLevelEnergy 2 1 = -(1377 / 1280) := by
  unfold atomicLevelEnergy
  norm_num

theorem helium_level_energy_n1 :
    atomicLevelEnergy 1 2 = -(1377 / 80) := by
  unfold atomicLevelEnergy
  norm_num

theorem level_energy_matches_ionization :
    atomicLevelEnergy 1 1 = -E_ION_H_9 := by
  unfold atomicLevelEnergy E_ION_H_9
  norm_num

-- ============================================================
-- 5. EXTENSIONS: BOND LENGTH
-- ============================================================

theorem bond_length_k0 (r0 : ℚ) :
    bondLength r0 0 = r0 := by
  unfold bondLength
  simp

theorem bond_length_k1 (r0 : ℚ) :
    bondLength r0 1 = r0 * (16 / 9) := by
  unfold bondLength PHI9_Q
  simp

theorem bond_length_k2 (r0 : ℚ) :
    bondLength r0 2 = r0 * (256 / 81) := by
  unfold bondLength PHI9_Q
  norm_num

theorem unit_bond_length_k2 :
    bondLength 1 2 = 256 / 81 := by
  unfold bondLength PHI9_Q
  norm_num

-- ============================================================
-- 6. EXTENSIONS: BOND ANGLE
-- ============================================================

theorem bond_angle_9 :
    helicalBondAngle 9 = 36 := by
  unfold helicalBondAngle THETA9_Q
  norm_num

theorem bond_angle_3 :
    helicalBondAngle 3 = 108 := by
  unfold helicalBondAngle THETA9_Q
  norm_num

theorem bond_angle_2 :
    helicalBondAngle 2 = 162 := by
  unfold helicalBondAngle THETA9_Q
  norm_num

theorem bond_angle_general (n : ℚ) (hn : n ≠ 0) :
    helicalBondAngle n * n = THETA9_Q := by
  unfold helicalBondAngle
  field_simp [hn]

-- ============================================================
-- 7. EXTENSIONS: pH AND pOH
-- ============================================================

theorem ph_from_poh_zero :
    phFromPoh 0 = 9 := by
  unfold phFromPoh
  norm_num

theorem ph_from_poh_neutral :
    phFromPoh PH_NEUTRAL_9 = PH_NEUTRAL_9 := by
  unfold phFromPoh PH_NEUTRAL_9
  norm_num

theorem ph_from_poh_nine :
    phFromPoh 9 = 0 := by
  unfold phFromPoh
  norm_num

-- ============================================================
-- 8. EXTENSIONS: HALF-LIFE
-- ============================================================

theorem first_order_half_life_one :
    firstOrderHalfLife (1 / 3) = 1 := by
  unfold firstOrderHalfLife T9_Q
  norm_num

theorem first_order_half_life_general (k : ℚ) (hk : k ≠ 0) :
    firstOrderHalfLife k * k = T9_Q := by
  unfold firstOrderHalfLife
  field_simp [hk]

theorem second_order_half_life_one :
    secondOrderHalfLife 1 1 = 1 := by
  unfold secondOrderHalfLife
  norm_num

theorem second_order_half_life_general (k A0 : ℚ) (hk : k ≠ 0) (hA : A0 ≠ 0) :
    secondOrderHalfLife k A0 * (k * A0) = 1 := by
  unfold secondOrderHalfLife
  field_simp [hk, hA]

-- ============================================================
-- 9. EXTENSIONS: GIBBS BOUNDARY CASES
-- ============================================================

theorem gibbs_H_zero (T S : ℚ) :
    gibbsFreeEnergy 0 T S = -(T * S) := by
  unfold gibbsFreeEnergy
  ring

theorem gibbs_S_zero (H T : ℚ) :
    gibbsFreeEnergy H T 0 = H := by
  unfold gibbsFreeEnergy
  ring

-- ============================================================
-- 10. EXTENSIONS: CONSTANT COHERENCE
-- ============================================================

theorem R_9_eq_K_B_9 :
    R_9 = K_B_9 := by
  unfold R_9 K_B_9
  norm_num

theorem N_A_9_is_E9_squared :
    N_A_9 = E_9_Q ^ 2 := by
  unfold N_A_9 E_9_Q
  norm_num

theorem ph_neutral_double_is_E9 :
    PH_NEUTRAL_9 * 2 = E_9_Q := by
  unfold PH_NEUTRAL_9 E_9_Q
  norm_num

theorem ionization_explicit_form :
    E_ION_H_9 = (68 / 5) * (81 / 256) := by
  unfold E_ION_H_9
  rfl

end CanonBase9.Chemistry

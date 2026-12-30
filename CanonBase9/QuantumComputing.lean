import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `QuantumComputing` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.QuantumComputing

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def E9_Q : ℚ := 9

def SEED_9_QC : ℤ := 42
def ROTATION_ANGLE_9 : ℚ := 36

def spaceDimension (nQubits : Nat) : Nat :=
  2 ^ nQubits

def isDeutschConstant (f0 f1 : ℤ) : Bool :=
  f0 == f1

def teleportationClassicalBits : Nat := 2

def tGatePhase : ℚ := PI9_Q / 4

theorem one_qubit_space :
    spaceDimension 1 = 2 := by
  unfold spaceDimension
  rfl

theorem two_qubit_space :
    spaceDimension 2 = 4 := by
  unfold spaceDimension
  rfl

theorem deutsch_constant_example :
    isDeutschConstant 1 1 = true := by
  unfold isDeutschConstant
  decide

theorem deutsch_balanced_example :
    isDeutschConstant 0 1 = false := by
  unfold isDeutschConstant
  decide

theorem exact_t_gate_phase :
    tGatePhase = 64 / 81 := by
  unfold tGatePhase PI9_Q
  norm_num

theorem teleportation_two_bits :
    teleportationClassicalBits = 2 := by
  unfold teleportationClassicalBits
  rfl

theorem zero_qubit_space :
    spaceDimension 0 = 1 := by
  unfold spaceDimension
  rfl

theorem deutsch_symmetric (f0 f1 : ℤ) :
    isDeutschConstant f0 f1 = isDeutschConstant f1 f0 := by
  unfold isDeutschConstant
  by_cases h : f0 = f1
  · subst h
    rfl
  · have h2 : f1 ≠ f0 := fun hba => h hba.symm
    simp [h, h2]

theorem rotation9_nine_times_theta9 :
    9 * ROTATION_ANGLE_9 = THETA9_Q := by
  unfold ROTATION_ANGLE_9 THETA9_Q
  norm_num

end CanonBase9.QuantumComputing

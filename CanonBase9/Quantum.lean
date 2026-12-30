import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `Quantum` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Quantum

def PHI9_Q : ℚ := 16 / 9
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def H9_PLANCK : ℚ := 81 / 16
def ALPHA9 : ℚ := 8 / 121

def complexMul (z1 z2 : ℚ × ℚ) : ℚ × ℚ :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def I9 : ℚ × ℚ := (0, 1)
def I9_NEG : ℚ × ℚ := (0, -1)
def I9_SQ : ℚ × ℚ := (-1, 0)
def I9_UNIT : ℚ × ℚ := (1, 0)

def energyLevels (n : ℚ) (k : ℤ) : ℚ :=
  F0_Q * n * (PHI9_Q ^ k)

def oscillatorLevels (n omega : ℚ) (k : ℤ) : ℚ :=
  H9_PLANCK * omega * (n + (1 / 2 : ℚ)) * (PHI9_Q ^ k)

def spin (alpha : ℚ := ALPHA9) : ℚ :=
  (1 / 2 : ℚ) * alpha

def entanglement (f1 f2 : ℚ) (k : ℤ) : Prop :=
  f1 = f2 * (PHI9_Q ^ k)

theorem i9_squared :
    complexMul I9 I9 = I9_SQ := by
  unfold complexMul I9 I9_SQ
  norm_num

theorem i9_fourth :
    complexMul (complexMul I9 I9) (complexMul I9 I9) = I9_UNIT := by
  unfold complexMul I9 I9_UNIT
  norm_num

theorem canonical_spin :
    spin ALPHA9 = 4 / 121 := by
  unfold spin ALPHA9
  norm_num

theorem energy_levels_k0 (n : ℚ) :
    energyLevels n 0 = (81 / 2 : ℚ) * n := by
  unfold energyLevels F0_Q
  simp

theorem entanglement_reflexive (f : ℚ) :
    entanglement f f 0 := by
  unfold entanglement
  simp

theorem i9_times_neg :
    complexMul I9 I9_NEG = I9_UNIT := by
  unfold complexMul I9 I9_NEG I9_UNIT
  norm_num

theorem zero_point_oscillator_k0 (omega : ℚ) :
    oscillatorLevels 0 omega 0 = (81 / 32 : ℚ) * omega := by
  unfold oscillatorLevels H9_PLANCK
  simp
  ring

theorem f0_eight_times_h9 :
    F0_Q = 8 * H9_PLANCK := by
  unfold F0_Q H9_PLANCK
  norm_num

end CanonBase9.Quantum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.QuantumPhysics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def C9_Q : ℚ := 9
def HBAR9_Q : ℚ := 81 / 16
def ALPHA9_Q : ℚ := 8 / 121

def imaginaryPair9 : ℚ × ℚ := (0, 1)

def multiplyPair9 (z1 z2 : ℚ × ℚ) : ℚ × ℚ :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def quantumEnergyLevel (n : ℚ) (k : ℤ) : ℚ :=
  F0_Q * n * (PHI9_Q ^ k)

def helicalSpin (alpha : ℚ := ALPHA9_Q) : ℚ :=
  (1 / 2 : ℚ) * alpha

def ftUncertaintyBound : ℚ :=
  1 / THETA9_Q

def quantumDecoherence (p0 : ℚ) (expK : ℤ) : ℚ :=
  p0 * (PHI9_Q ^ expK)

theorem i9_squared_is_minus_one :
    multiplyPair9 imaginaryPair9 imaginaryPair9 = (-1, 0) := by
  unfold multiplyPair9 imaginaryPair9
  norm_num

theorem i9_fourth_is_one :
    multiplyPair9
      (multiplyPair9 imaginaryPair9 imaginaryPair9)
      (multiplyPair9 imaginaryPair9 imaginaryPair9) = (1, 0) := by
  unfold multiplyPair9 imaginaryPair9
  norm_num

theorem electron_spin_exact :
    helicalSpin ALPHA9_Q = 4 / 121 := by
  unfold helicalSpin ALPHA9_Q
  norm_num

theorem uncertainty_bound_exact :
    ftUncertaintyBound = 1 / 324 := by
  unfold ftUncertaintyBound THETA9_Q
  norm_num

theorem energy_level_k_zero (n : ℚ) :
    quantumEnergyLevel n 0 = F0_Q * n := by
  unfold quantumEnergyLevel
  simp

theorem decoherence_k_zero (p0 : ℚ) :
    quantumDecoherence p0 0 = p0 := by
  unfold quantumDecoherence
  simp

end CanonBase9.QuantumPhysics
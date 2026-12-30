import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.NuclearPhysics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def CS9_Q : ℚ := 342
def C9_Q : ℚ := 9
def HBAR9_Q : ℚ := 81 / 16
def M_NUCLEON9_Q : ℚ := 729
def R0_NUCLEAR_Q : ℚ := 1 / 9

def massDefect9 (z n mNucleus : ℚ) : ℚ :=
  (z * M_NUCLEON9_Q + n * M_NUCLEON9_Q) - mNucleus

def equivalentBindingEnergy9 (deltaM : ℚ) : ℚ :=
  deltaM * (C9_Q ^ 2)

def harmonicBindingEnergy9 (a : ℚ) (expPhi : ℤ) (fractionFactor : ℚ) : ℚ :=
  F0_Q * a * (PHI9_Q ^ expPhi) * fractionFactor

def nuclearDecay9 (n0 : ℚ) (expPhi : ℤ) : ℚ :=
  n0 * (PHI9_Q ^ expPhi)

def reactionQFactor9 (mInitial mFinal : ℚ) : ℚ :=
  (mInitial - mFinal) * (C9_Q ^ 2)

theorem unit_equivalent_binding_energy :
    equivalentBindingEnergy9 1 = 81 := by
  unfold equivalentBindingEnergy9 C9_Q
  norm_num

theorem nuclear_decay_k_zero (n0 : ℚ) :
    nuclearDecay9 n0 0 = n0 := by
  unfold nuclearDecay9
  simp

theorem reaction_q_factor_zero (m : ℚ) :
    reactionQFactor9 m m = 0 := by
  unfold reactionQFactor9
  ring

theorem mass_defect_symmetric_in_z_n (z n mNucleus : ℚ) :
    massDefect9 z n mNucleus = massDefect9 n z mNucleus := by
  unfold massDefect9
  ring

theorem nucleons_in_c9_cubed :
    M_NUCLEON9_Q = C9_Q ^ 3 := by
  unfold M_NUCLEON9_Q C9_Q
  norm_num

end CanonBase9.NuclearPhysics
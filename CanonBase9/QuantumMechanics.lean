import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.QuantumMechanics

def HBAR_9 : ℚ := 81 / 16
def ALPHA_9 : ℚ := 8 / 121
def E9_Q : ℚ := 9
def T9_Q : ℚ := 1 / 3
def PHI9_Q : ℚ := 16 / 9
def NORMALIZATION_9 : ℚ := T9_Q

def hydrogenEnergyLevel (n : ℚ) : ℚ :=
  -(1377 / (320 * (n ^ 2)))

def energyTransition (ni nf : ℚ) : ℚ :=
  hydrogenEnergyLevel ni - hydrogenEnergyLevel nf

def transitionFrequency (ni nf : ℚ) : ℚ :=
  energyTransition ni nf / HBAR_9

def scalarFidelity (a b : ℚ) : ℚ :=
  (a * b) ^ 2

def probabilityDensity (psi : ℚ) : ℚ :=
  psi ^ 2

theorem normalization_is_t9 :
    NORMALIZATION_9 = 1 / 3 := by
  unfold NORMALIZATION_9 T9_Q
  norm_num

theorem hydrogen_ground_level :
    hydrogenEnergyLevel 1 = -(1377 / 320) := by
  unfold hydrogenEnergyLevel
  norm_num

theorem same_level_transition (n : ℚ) :
    energyTransition n n = 0 := by
  unfold energyTransition
  ring

theorem symmetric_fidelity (a b : ℚ) :
    scalarFidelity a b = scalarFidelity b a := by
  unfold scalarFidelity
  ring

end CanonBase9.QuantumMechanics
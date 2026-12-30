import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Thermodynamics

def R_9 : ℚ := 81 / 16
def K_B_9 : ℚ := 81 / 16
def SIGMA_9 : ℚ := 9 / 8
def ZERO_9 : ℚ := 1
def T_REF_9 : ℚ := 18
def E9_Q : ℚ := 9
def PHI9_Q : ℚ := 16 / 9

def firstLaw (q w : ℚ) : ℚ :=
  q - w

def secondLawEntropy (q t : ℚ) : ℚ :=
  q / t

def thirdLaw : ℚ :=
  ZERO_9

def idealGasInternalEnergy (n cv t : ℚ) : ℚ :=
  n * cv * t

def enthalpy (u p v : ℚ) : ℚ :=
  u + p * v

def isothermalProcess (p1 v1 v2 : ℚ) : ℚ :=
  p1 * v1 / v2

def isochoricProcess (p1 t1 t2 : ℚ) : ℚ :=
  p1 * t2 / t1

def isobaricProcess (v1 t1 t2 : ℚ) : ℚ :=
  v1 * t2 / t1

def heatConduction (k a dT dx : ℚ) : ℚ :=
  k * a * dT / dx

def heatConvection (h a dT : ℚ) : ℚ :=
  h * a * dT

def stefanBoltzmannRadiation (epsilon a t : ℚ) : ℚ :=
  epsilon * SIGMA_9 * a * t ^ 4

def helmholtzFreeEnergy (u t s : ℚ) : ℚ :=
  u - t * s

def gibbsFreeEnergy (h t s : ℚ) : ℚ :=
  h - t * s

def freeEnthalpy (g t s : ℚ) : ℚ :=
  g + t * s

def grandCanonicalPotential (u t s mu n : ℚ) : ℚ :=
  u - t * s - mu * n

theorem third_law_equals_one :
    thirdLaw = 1 := by
  unfold thirdLaw ZERO_9
  norm_num

theorem free_enthalpy_inverse_gibbs (h t s : ℚ) :
    freeEnthalpy (gibbsFreeEnergy h t s) t s = h := by
  unfold freeEnthalpy gibbsFreeEnergy
  ring

theorem isothermal_process_identity (p1 v1 : ℚ) (hv : v1 ≠ 0) :
    isothermalProcess p1 v1 v1 = p1 := by
  unfold isothermalProcess
  field_simp [hv]

theorem convection_linear_in_delta_t (h a dT1 dT2 : ℚ) :
    heatConvection h a (dT1 + dT2) = heatConvection h a dT1 + heatConvection h a dT2 := by
  unfold heatConvection
  ring

end CanonBase9.Thermodynamics
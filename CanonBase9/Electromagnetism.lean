import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Electromagnetism

def EPSILON_0_9 : ℚ := 1
def MU_0_9 : ℚ := 1
def C_9 : ℚ := 9
def E_9 : ℚ := 9
def Z_0_9 : ℚ := 1
def K_E_9 : ℚ := 1 / 4
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def baseCoulombForce (q1 q2 r : ℚ) : ℚ :=
  K_E_9 * q1 * q2 / (r ^ 2)

def baseElectricField (q r : ℚ) : ℚ :=
  K_E_9 * q / (r ^ 2)

def gaussFluxLaw (totalCharge : ℚ) : ℚ :=
  totalCharge / EPSILON_0_9

def inducedEmf (deltaFlux deltaT : ℚ) : ℚ :=
  -deltaFlux / deltaT

def waveMagneticField (E c : ℚ := C_9) : ℚ :=
  E / c

def canonicalPoyntingVector (Ex Ey Ez Bx By Bz : ℚ) : ℚ × ℚ × ℚ :=
  ( (Ey * Bz - Ez * By) / MU_0_9
  , (Ez * Bx - Ex * Bz) / MU_0_9
  , (Ex * By - Ey * Bx) / MU_0_9 )

def emEnergyDensity (E B : ℚ) : ℚ :=
  (1 / 2 : ℚ) * EPSILON_0_9 * (E ^ 2) + (1 / 2 : ℚ) * (1 / MU_0_9) * (B ^ 2)

def maxwellAmpere (J dE_dt : ℚ) : ℚ :=
  MU_0_9 * J + MU_0_9 * EPSILON_0_9 * dE_dt

def ohmsLaw (V R : ℚ) : ℚ :=
  V / R

def lcResonanceSquared (L C : ℚ) : ℚ :=
  1 / (L * C)

def reflectionCoefficient (n1 n2 : ℚ) : ℚ :=
  ((n1 - n2) / (n1 + n2)) ^ 2

def transmissionCoefficient (n1 n2 : ℚ) : ℚ :=
  1 - reflectionCoefficient n1 n2

theorem unit_canon_coulomb :
    baseCoulombForce 2 2 1 = 1 := by
  unfold baseCoulombForce K_E_9
  norm_num

theorem wave_field_at_canon_light :
    waveMagneticField 9 C_9 = 1 := by
  unfold waveMagneticField C_9
  norm_num

theorem canonical_poynting_axes :
    canonicalPoyntingVector 1 0 0 0 1 0 = (0, 0, 1) := by
  unfold canonicalPoyntingVector MU_0_9
  norm_num

theorem lc_resonance_squared_example :
    lcResonanceSquared 2 (1 / 2) = 1 := by
  unfold lcResonanceSquared
  norm_num

theorem reflection_plus_transmission_one (n1 n2 : ℚ) (_h : n1 + n2 ≠ 0) :
    reflectionCoefficient n1 n2 + transmissionCoefficient n1 n2 = 1 := by
  unfold transmissionCoefficient reflectionCoefficient
  ring

theorem unit_ohms_law (V : ℚ) :
    ohmsLaw V 1 = V := by
  unfold ohmsLaw
  norm_num

theorem unit_gauss_flux (totalCharge : ℚ) :
    gaussFluxLaw totalCharge = totalCharge := by
  unfold gaussFluxLaw EPSILON_0_9
  norm_num

theorem zero_em_energy_density :
    emEnergyDensity 0 0 = 0 := by
  unfold emEnergyDensity EPSILON_0_9 MU_0_9
  norm_num

end CanonBase9.Electromagnetism
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.ParticlePhysics

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def F0_Q : ℚ := 81 / 2
def C9_Q : ℚ := 9
def HBAR9_Q : ℚ := 81 / 16
def ALPHA9_Q : ℚ := 8 / 121
def ALPHA_S9_Q : ℚ := 1 / 9
def ALPHA_W9_Q : ℚ := 1 / 32
def ALPHA_G9_Q : ℚ := 1 / 16
def M_HIGGS9_Q : ℚ := 729

def strongCoupling : ℚ := ALPHA_S9_Q
def weakCoupling : ℚ := ALPHA_W9_Q
def gravityCoupling : ℚ := ALPHA_G9_Q

def darkMatterDensity : ℚ := 1 / 4
def darkEnergyDensity : ℚ := 3 / 4

def crossSection9 (ampSquared : ℚ) (k : ℤ) : ℚ :=
  F0_Q * ampSquared * (PHI9_Q ^ k)

theorem strong_plus_gravity_coupling :
    strongCoupling + gravityCoupling = 25 / 144 := by
  unfold strongCoupling gravityCoupling ALPHA_S9_Q ALPHA_G9_Q
  norm_num

theorem particle_cosmo_densities_sum :
    darkMatterDensity + darkEnergyDensity = 1 := by
  unfold darkMatterDensity darkEnergyDensity
  norm_num

theorem higgs_mass_is_c9_cubed :
    M_HIGGS9_Q = C9_Q ^ 3 := by
  unfold M_HIGGS9_Q C9_Q
  norm_num

theorem cross_section_k_zero (amp : ℚ) :
    crossSection9 amp 0 = F0_Q * amp := by
  unfold crossSection9
  simp

end CanonBase9.ParticlePhysics
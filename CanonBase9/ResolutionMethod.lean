import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.ResolutionMethod

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_Q : ℚ := 324
def HBAR9_Q : ℚ := 81 / 16
def E9_Q : ℚ := 9
def CS9_Q : ℚ := 342
def G9_Q : ℚ := 81 / 256

structure HelicalPair where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

def mulPair (u v : HelicalPair) : HelicalPair :=
  { re := u.re * v.re - u.im * v.im
  , im := u.re * v.im + u.im * v.re }

def i9 : HelicalPair :=
  { re := 0, im := 1 }

def orbitalPeriodSquared (r0 M G : ℚ) (k2 : Nat) : ℚ :=
  (4 * PI9_Q * PI9_Q * (r0 ^ 3) / (G * M)) * (PHI9_Q ^ k2)

def dnaBaseFrequency (cs lambda9 : ℚ) (k : Nat) : ℚ :=
  (cs / lambda9) * (PHI9_Q ^ k)

def baseBindingEnergy : ℚ :=
  59049 / 1024

theorem i9_squared_is_minus_one :
    mulPair i9 i9 = { re := -1, im := 0 } := by
  unfold mulPair i9
  norm_num

theorem i9_fourth_is_one :
    mulPair (mulPair i9 i9) (mulPair i9 i9) = { re := 1, im := 0 } := by
  unfold mulPair i9
  norm_num

theorem orbital_period_canonical_case :
    orbitalPeriodSquared 81 729 G9_Q 2 = (2 : ℚ) ^ 34 / (3 : ℚ) ^ 10 := by
  unfold orbitalPeriodSquared PI9_Q G9_Q PHI9_Q
  norm_num

theorem magnetic_resonance_denominator_and_frequency :
    (2 * PI9_Q * (27 / 4) * HBAR9_Q = 216) ∧ (((243 : ℚ) / 4) / 216 = 9 / 32) := by
  unfold PI9_Q HBAR9_Q
  norm_num

theorem dna_k0_equals_38 :
    dnaBaseFrequency CS9_Q 9 0 = 38 := by
  unfold dnaBaseFrequency CS9_Q
  simp
  norm_num

theorem binding_energy_factorization :
    baseBindingEnergy = (9 : ℚ) ^ 5 / (2 : ℚ) ^ 10 := by
  unfold baseBindingEnergy
  norm_num

end CanonBase9.ResolutionMethod
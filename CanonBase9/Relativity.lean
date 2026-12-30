import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Relativity

def C_9 : ℚ := 9
def G_9 : ℚ := 81 / 256
def HBAR_9 : ℚ := 81 / 16
def ALPHA_9 : ℚ := 8 / 121

def gammaSquared (v c : ℚ) : ℚ :=
  1 / (1 - (v / c) ^ 2)

def restEnergy (m0 c : ℚ) : ℚ :=
  m0 * c ^ 2

def restEnergySquared (m0 c : ℚ) : ℚ :=
  m0 ^ 2 * c ^ 4

def energyMomentumSquared (p m0 c : ℚ) : ℚ :=
  p ^ 2 * c ^ 2 + m0 ^ 2 * c ^ 4

def spacetimeIntervalSquared (dx dt c : ℚ) : ℚ :=
  c ^ 2 * dt ^ 2 - dx ^ 2

def schwarzschildRadius (M G c : ℚ) : ℚ :=
  2 * G * M / c ^ 2

theorem energy_at_rest_zero_momentum (m0 c : ℚ) :
    energyMomentumSquared 0 m0 c = restEnergySquared m0 c := by
  unfold energyMomentumSquared restEnergySquared
  ring

theorem rest_energy_squared (m0 c : ℚ) :
    (restEnergy m0 c) ^ 2 = restEnergySquared m0 c := by
  unfold restEnergy restEnergySquared
  ring

theorem null_interval_at_light (dx dt : ℚ) (h : dx = C_9 * dt) :
    spacetimeIntervalSquared dx dt C_9 = 0 := by
  unfold spacetimeIntervalSquared C_9
  rw [h]
  simp [C_9]
  ring

theorem gamma_squared_at_rest (c : ℚ) (_hc : c ≠ 0) :
    gammaSquared 0 c = 1 := by
  unfold gammaSquared
  simp

end CanonBase9.Relativity
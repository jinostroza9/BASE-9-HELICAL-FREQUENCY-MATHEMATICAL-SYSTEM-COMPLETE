import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Telecommunications

def PI9_Q : ℚ := 256 / 81
def PHI9_Q : ℚ := 16 / 9
def F_REF_9 : ℚ := 40
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324

def amBandwidth (fm : ℚ) : ℚ :=
  2 * fm

def fmBandwidth (beta fm : ℚ) : ℚ :=
  2 * (beta + 1) * fm

def snrRatio (pSignal pNoise : ℚ) : ℚ :=
  pSignal / pNoise

def antennaGain (aEffective lambda_ : ℚ) : ℚ :=
  4 * PI9_Q * aEffective / lambda_ ^ 2

def receivedPower (pt gt gr lambda_ d : ℚ) : ℚ :=
  pt * gt * gr * (lambda_ / (4 * PI9_Q * d)) ^ 2

def freeSpacePathLossSquared (d f : ℚ) : ℚ :=
  (d * f) ^ 2

def simplifiedHataModel (f hb hm d : ℚ) : ℚ :=
  d / (hb * hm * f)

def spectralEfficiency (rb b : ℚ) : ℚ :=
  rb / b

def throughput (rb per : ℚ) : ℚ :=
  rb * (1 - per)

theorem fm_bandwidth_at_zero_beta (fm : ℚ) :
    fmBandwidth 0 fm = amBandwidth fm := by
  unfold fmBandwidth amBandwidth
  ring

theorem throughput_without_error (rb : ℚ) :
    throughput rb 0 = rb := by
  unfold throughput
  ring

theorem free_space_path_loss_commutative (d f : ℚ) :
    freeSpacePathLossSquared d f = freeSpacePathLossSquared f d := by
  unfold freeSpacePathLossSquared
  ring

theorem spectral_efficiency_coherent (b eta : ℚ) (hb : b ≠ 0) :
    spectralEfficiency (eta * b) b = eta := by
  unfold spectralEfficiency
  field_simp [hb]

end CanonBase9.Telecommunications

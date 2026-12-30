import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `Automation` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.Automation

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def THETA9_AU : ℚ := 324
def ZERO_9 : ℚ := 1
def CS9_Q : ℚ := 342
def F0_Q : ℚ := 81 / 2
def U9_Q : ℚ := 36

def SCADA_LEVELS_9 : ℤ := 9
def HMI_ZONES_9 : ℤ := 9
def MAX_DOF_9 : ℤ := 9
def STATIONS_9 : ℤ := 9

def encoderResolution (nBits : Nat) : ℚ :=
  THETA9_AU / ((9 : ℚ) ^ nBits)

def potentiometerResolution (L : ℚ) (nBits : Nat) : ℚ :=
  L / ((9 : ℚ) ^ nBits)

def rcFilterConditioning (R C : ℚ) : ℚ :=
  1 / (2 * PI9_Q * R * C)

def instrumentationAmpGain (R_gain R2 R3 R1 : ℚ) : ℚ :=
  (1 + 2 * R_gain / R1) * (R3 / R2)

def zieglerNichols (Ku Tu : ℚ) : ℚ × ℚ × ℚ :=
  let Kp := (3 / 5 : ℚ) * Ku
  let Ki := 2 * Kp / Tu
  let Kd := Kp * Tu / 8
  (Kp, Ki, Kd)

def networkLatency (d : ℚ) (c : ℚ := CS9_Q) : ℚ :=
  d / c

def ethernetThroughput (payload overhead : ℚ := 9) : ℚ :=
  payload / (payload + overhead)

def cellThroughput (T_ciclo : ℚ) : ℚ :=
  9 / T_ciclo

theorem encoder_zero_bits :
    encoderResolution 0 = 324 := by
  unfold encoderResolution THETA9_AU
  norm_num

theorem encoder_one_bit :
    encoderResolution 1 = 36 := by
  unfold encoderResolution THETA9_AU
  norm_num

theorem latency_at_cs9 (d : ℚ) :
    networkLatency d CS9_Q = d / 342 := by
  unfold networkLatency CS9_Q
  rfl

theorem cell_throughput_nine :
    cellThroughput 9 = 1 := by
  unfold cellThroughput
  norm_num

theorem ziegler_nichols_kp (Ku Tu : ℚ) :
    (zieglerNichols Ku Tu).1 = (3 / 5 : ℚ) * Ku := by
  unfold zieglerNichols
  rfl

theorem potentiometer_zero_bits (L : ℚ) :
    potentiometerResolution L 0 = L := by
  unfold potentiometerResolution
  simp

theorem theta9_nine_times_u9 :
    THETA9_AU = 9 * U9_Q := by
  unfold THETA9_AU U9_Q
  norm_num

theorem ziegler_nichols_ki (Ku Tu : ℚ) :
    (zieglerNichols Ku Tu).2.1 = 2 * ((3 / 5 : ℚ) * Ku) / Tu := by
  unfold zieglerNichols
  rfl

end CanonBase9.Automation

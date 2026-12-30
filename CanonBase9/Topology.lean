import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Topology

def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81

def pureHelicalDistanceSq (r1 t1 r2 t2 : ℚ) : ℚ :=
  let dr := r2 - r1
  let dt := r2 * t2 - r1 * t1
  dr ^ 2 + dt ^ 2

def topologicalSpiralRadius (r0 : ℚ) (k : Nat) : ℚ :=
  r0 * (PHI9_Q ^ k)

theorem pure_distance_nonneg (r1 t1 r2 t2 : ℚ) :
    0 ≤ pureHelicalDistanceSq r1 t1 r2 t2 := by
  unfold pureHelicalDistanceSq
  dsimp only
  have h1 : 0 ≤ (r2 - r1) ^ 2 := sq_nonneg (r2 - r1)
  have h2 : 0 ≤ (r2 * t2 - r1 * t1) ^ 2 := sq_nonneg (r2 * t2 - r1 * t1)
  linarith

theorem pure_distance_reflexive (r t : ℚ) :
    pureHelicalDistanceSq r t r t = 0 := by
  unfold pureHelicalDistanceSq
  dsimp only
  ring

theorem pure_distance_symmetric (r1 t1 r2 t2 : ℚ) :
    pureHelicalDistanceSq r1 t1 r2 t2 =
      pureHelicalDistanceSq r2 t2 r1 t1 := by
  unfold pureHelicalDistanceSq
  dsimp only
  ring

theorem spiral_radius_step_zero (r0 : ℚ) :
    topologicalSpiralRadius r0 0 = r0 := by
  unfold topologicalSpiralRadius
  simp

theorem spiral_radius_step_one (r0 : ℚ) :
    topologicalSpiralRadius r0 1 = r0 * (16 / 9) := by
  unfold topologicalSpiralRadius PHI9_Q
  simp

theorem spiral_radius_step_two_is_pi9 :
    topologicalSpiralRadius 1 2 = PI9_Q := by
  unfold topologicalSpiralRadius PHI9_Q PI9_Q
  norm_num

theorem nine_step_cycle_324 :
    (9 : ℚ) * U9_Q = THETA9_Q := by
  unfold U9_Q THETA9_Q
  norm_num

end CanonBase9.Topology

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.AlgebraicGeometry

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def T9_Q : ℚ := 1 / 3
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324

def ellipticCurveSquared (x a b : ℚ) : ℚ :=
  x ^ 3 + a * x + b

def helicalParabola (a x : ℚ) : ℚ :=
  a * (x ^ 2)

def helicalHyperbolaSquared (a b x : ℚ) : ℚ :=
  (b ^ 2) * ((x ^ 2) / (a ^ 2) - 1)

def lineIntersection (a1 b1 c1 a2 b2 c2 : ℚ) : ℚ × ℚ × ℚ :=
  (b1 * c2 - c1 * b2, c1 * a2 - a1 * c2, a1 * b2 - b1 * a2)

theorem elliptic_curve_origin (a b : ℚ) :
    ellipticCurveSquared 0 a b = b := by
  unfold ellipticCurveSquared
  ring

theorem parabola_at_origin (a : ℚ) :
    helicalParabola a 0 = 0 := by
  unfold helicalParabola
  ring

theorem line_intersection_example :
    lineIntersection 1 0 0 0 1 0 = (0, 0, 1) := by
  unfold lineIntersection
  norm_num

theorem hyperbola_at_vertex (a b : ℚ) (ha : a ≠ 0) :
    helicalHyperbolaSquared a b a = 0 := by
  unfold helicalHyperbolaSquared
  field_simp [ha]
  ring

theorem pi9_is_phi9_squared :
    PI9_Q = PHI9_Q ^ 2 := by
  unfold PI9_Q PHI9_Q
  norm_num

theorem theta9_is_nine_times_u9 :
    THETA9_Q = 9 * U9_Q := by
  unfold THETA9_Q U9_Q
  norm_num

theorem parabola_at_one (a : ℚ) :
    helicalParabola a 1 = a := by
  unfold helicalParabola
  ring

theorem elliptic_curve_at_one (a b : ℚ) :
    ellipticCurveSquared 1 a b = 1 + a + b := by
  unfold ellipticCurveSquared
  ring

end CanonBase9.AlgebraicGeometry
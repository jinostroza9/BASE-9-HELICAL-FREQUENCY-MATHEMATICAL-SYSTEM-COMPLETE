import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Vectors

def PHI9_Q : ℚ := 16 / 9
def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36
def N_CHROMATIC_NOTES : ℤ := 12
def ANGLE_PER_NOTE : ℤ := 27

structure Vector3_9 where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

def addV3 (u v : Vector3_9) : Vector3_9 :=
  { x := u.x + v.x, y := u.y + v.y, z := u.z + v.z }

def subV3 (u v : Vector3_9) : Vector3_9 :=
  { x := u.x - v.x, y := u.y - v.y, z := u.z - v.z }

def scaleV3 (c : ℚ) (v : Vector3_9) : Vector3_9 :=
  { x := c * v.x, y := c * v.y, z := c * v.z }

def dotProductV3 (u v : Vector3_9) : ℚ :=
  u.x * v.x + u.y * v.y + u.z * v.z

def normSqV3 (v : Vector3_9) : ℚ :=
  dotProductV3 v v

def crossProductV3 (u v : Vector3_9) : Vector3_9 :=
  { x := u.y * v.z - u.z * v.y
  , y := u.z * v.x - u.x * v.z
  , z := u.x * v.y - u.y * v.x }

def layerRadius3x3 (rBase : ℚ) (layer : Nat) : ℚ :=
  rBase * (PHI9_Q ^ (layer / 3))

theorem chromatic_lattice_closes_theta9 :
    N_CHROMATIC_NOTES * ANGLE_PER_NOTE = 324 := by
  unfold N_CHROMATIC_NOTES ANGLE_PER_NOTE
  norm_num

theorem dot_product_commutative (u v : Vector3_9) :
    dotProductV3 u v = dotProductV3 v u := by
  unfold dotProductV3
  ring

theorem norm_sq_nonneg (v : Vector3_9) :
    0 ≤ normSqV3 v := by
  unfold normSqV3 dotProductV3
  have hx : 0 ≤ v.x * v.x := mul_self_nonneg v.x
  have hy : 0 ≤ v.y * v.y := mul_self_nonneg v.y
  have hz : 0 ≤ v.z * v.z := mul_self_nonneg v.z
  linarith

theorem cross_product_antisymmetric_x (u v : Vector3_9) :
    (crossProductV3 u v).x = -(crossProductV3 v u).x := by
  unfold crossProductV3
  ring

theorem layer_radius_zero (rBase : ℚ) :
    layerRadius3x3 rBase 0 = rBase := by
  unfold layerRadius3x3
  simp

end CanonBase9.Vectors

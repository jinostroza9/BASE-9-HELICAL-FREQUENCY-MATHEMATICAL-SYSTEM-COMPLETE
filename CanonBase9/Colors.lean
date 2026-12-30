import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Colors

def RGB9_LEVELS : ℤ := 9
def THETA9_Q : ℚ := 324
def PHI9_Q : ℚ := 16 / 9

structure ColorRGB9 where
  r : ℚ
  g : ℚ
  b : ℚ
  deriving DecidableEq, Repr

def channelRGB9ToRGB10 (c9 : ℚ) : ℚ :=
  c9 * 255 / 8

def blendChannel9 (c1 c2 : ℚ) (k : Nat) : ℚ :=
  (c1 + c2) * (PHI9_Q ^ k) / 2

def blendColor9 (u v : ColorRGB9) (k : Nat) : ColorRGB9 :=
  { r := blendChannel9 u.r v.r k
  , g := blendChannel9 u.g v.g k
  , b := blendChannel9 u.b v.b k }

theorem black_to_rgb10_is_zero :
    channelRGB9ToRGB10 0 = 0 := by
  unfold channelRGB9ToRGB10
  norm_num

theorem white_to_rgb10_is_255 :
    channelRGB9ToRGB10 8 = 255 := by
  unfold channelRGB9ToRGB10
  norm_num

theorem channel_blend_commutative (c1 c2 : ℚ) (k : Nat) :
    blendChannel9 c1 c2 k = blendChannel9 c2 c1 k := by
  unfold blendChannel9
  ring

theorem same_channel_blend_cycle_zero (c : ℚ) :
    blendChannel9 c c 0 = c := by
  unfold blendChannel9
  simp

theorem midpoint_to_rgb10 :
    channelRGB9ToRGB10 4 = 255 / 2 := by
  unfold channelRGB9ToRGB10
  norm_num

theorem same_color_blend_cycle_zero (u : ColorRGB9) :
    blendColor9 u u 0 = u := by
  unfold blendColor9 blendChannel9
  cases u
  simp

end CanonBase9.Colors

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.SquaringTheCircle

def PI9_Q : ℚ := 256 / 81

def squaringDiameter (L : ℚ) : ℚ :=
  (9 / 8) * L

def squaringRadius (L : ℚ) : ℚ :=
  squaringDiameter L / 2

def squareArea (L : ℚ) : ℚ :=
  L ^ 2

def canonCircleArea (L : ℚ) : ℚ :=
  PI9_Q * (squaringRadius L) ^ 2

theorem exact_squaring (L : ℚ) :
    squareArea L = canonCircleArea L := by
  unfold squareArea canonCircleArea squaringRadius squaringDiameter PI9_Q
  ring

theorem squaring_side_eight :
    squareArea 8 = 64 ∧ canonCircleArea 8 = 64 := by
  unfold squareArea canonCircleArea squaringRadius squaringDiameter PI9_Q
  norm_num

theorem squaring_side_648 :
    squareArea 648 = canonCircleArea 648 := by
  exact exact_squaring 648

end CanonBase9.SquaringTheCircle
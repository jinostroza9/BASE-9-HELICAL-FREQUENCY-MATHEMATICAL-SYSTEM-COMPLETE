import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false



/-!
Module `AbstractAlgebra` of the Canon Base 9 framework in exact arithmetic.
-/

namespace CanonBase9.AbstractAlgebra

def PHI9_Q : ℚ := 16 / 9

def addMod (n a b : Nat) : Nat :=
  (a + b) % n

def mulMod (n a b : Nat) : Nat :=
  (a * b) % n

def isCoprimeMod9 (a : Nat) : Bool :=
  Nat.gcd a 9 == 1

def isAdditiveHomomorphismMod9 (f : Nat → Nat) (a b : Nat) : Prop :=
  f (addMod 9 a b) = addMod 9 (f a) (f b)

theorem add_mod9_commutative (a b : Nat) :
    addMod 9 a b = addMod 9 b a := by
  unfold addMod
  rw [Nat.add_comm]

theorem add_mod9_associative (a b c : Nat) :
    addMod 9 (addMod 9 a b) c = addMod 9 a (addMod 9 b c) := by
  unfold addMod
  omega

theorem add_mod9_right_identity (a : Nat) :
    addMod 9 a 0 = a % 9 := by
  unfold addMod
  simp

theorem mul_mod9_commutative (a b : Nat) :
    mulMod 9 a b = mulMod 9 b a := by
  unfold mulMod
  rw [Nat.mul_comm]

theorem mul_mod9_right_identity (a : Nat) :
    mulMod 9 a 1 = a % 9 := by
  unfold mulMod
  simp

theorem coprime_mod9_two :
    isCoprimeMod9 2 = true := by
  unfold isCoprimeMod9
  decide

theorem not_coprime_mod9_three :
    isCoprimeMod9 3 = false := by
  unfold isCoprimeMod9
  decide

theorem remainder_two_to_nine_mod9 :
    (2 ^ 9) % 9 = 8 := by
  norm_num

theorem phi9_nonzero :
    PHI9_Q ≠ 0 := by
  unfold PHI9_Q
  norm_num

end CanonBase9.AbstractAlgebra

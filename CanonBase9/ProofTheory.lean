import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.ProofTheory

inductive ExprType where
  | atom : String → ExprType
  | function : ExprType → ExprType → ExprType
  | product : ExprType → ExprType → ExprType
  | sum : ExprType → ExprType → ExprType

structure SimpleSequent where
  antecedents : List String
  succedents : List String

def sequentAxiom (a : String) : SimpleSequent :=
  { antecedents := [a], succedents := [a] }

def identityTermQ (x : ℚ) : ℚ :=
  x

def compositionTermQ (f g : ℚ → ℚ) (x : ℚ) : ℚ :=
  g (f x)

def applicationTermQ (f : ℚ → ℚ) (x : ℚ) : ℚ :=
  f x

theorem curry_howard_identity {A : Prop} (h : A) : A := by
  exact h

theorem curry_howard_composition {A B C : Prop} (f : A → B) (g : B → C) (h : A) : C := by
  exact g (f h)

theorem curry_howard_conjunction_intro {A B : Prop} (ha : A) (hb : B) : A ∧ B := by
  exact ⟨ha, hb⟩

theorem conjunction_elim_left {A B : Prop} (h : A ∧ B) : A := by
  exact h.1

theorem conjunction_elim_right {A B : Prop} (h : A ∧ B) : B := by
  exact h.2

theorem coherent_q_composition (x : ℚ) :
    compositionTermQ (fun y => y + 1) (fun y => 2 * y) x = 2 * (x + 1) := by
  unfold compositionTermQ
  ring

theorem coherent_q_identity (x : ℚ) :
    identityTermQ x = x := by
  unfold identityTermQ
  rfl

theorem coherent_q_application (x : ℚ) :
    applicationTermQ (fun y => 3 * y + 1) x = 3 * x + 1 := by
  unfold applicationTermQ
  ring

theorem sequent_axiom_antecedents (a : String) :
    (sequentAxiom a).antecedents = [a] := by
  unfold sequentAxiom
  rfl

theorem sequent_axiom_succedents (a : String) :
    (sequentAxiom a).succedents = [a] := by
  unfold sequentAxiom
  rfl

end CanonBase9.ProofTheory

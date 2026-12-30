import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.CanonGraph

structure CanonNode where
  name : String
  value : ℚ
  frequency : Nat
  degree : Nat
  deriving Repr, DecidableEq

structure CanonEdge where
  source : String
  target : String
  weight : ℚ
  deriving Repr, DecidableEq

def sameValues (v1 v2 : ℚ) : Prop :=
  v1 = v2

def totalPairDegree (nodes : List CanonNode) : Nat :=
  (nodes.map (fun n => n.degree)).sum

def sumFrequencies (nodes : List CanonNode) : Nat :=
  (nodes.map (fun n => n.frequency)).sum

theorem equivalence_reflexive (v : ℚ) :
    sameValues v v := by
  rfl

theorem equivalence_symmetric (v1 v2 : ℚ) (h : sameValues v1 v2) :
    sameValues v2 v1 := by
  exact h.symm

theorem sum_frequencies_example :
    sumFrequencies [⟨"e9", 9, 10, 3⟩, ⟨"phi9", 16 / 9, 5, 2⟩] = 15 := by
  unfold sumFrequencies
  norm_num

theorem total_degree_example :
    totalPairDegree [⟨"e9", 9, 10, 3⟩, ⟨"phi9", 16 / 9, 5, 2⟩] = 5 := by
  unfold totalPairDegree
  norm_num

end CanonBase9.CanonGraph

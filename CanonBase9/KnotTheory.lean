import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.KnotTheory

def PI9_Q : ℚ := 256 / 81

def trivialCrossings : ℤ := 0
def trefoilCrossings : ℤ := 3
def figureEightCrossings : ℤ := 4
def fiveCrossings : ℤ := 5

def trivialGenus : ℤ := 0
def trefoilGenus : ℤ := 1
def figureEightGenus : ℤ := 1
def fiveGenus : ℤ := 2

def hopfCrossings : ℤ := 2
def borromeanCrossings : ℤ := 6

def hopfLinkingNum : ℤ := 1
def borromeanLinkingNum : ℤ := 0

def connectedSumCrossings (c1 c2 : ℤ) : ℤ :=
  c1 + c2

theorem connected_sum_commutative (c1 c2 : ℤ) :
    connectedSumCrossings c1 c2 = connectedSumCrossings c2 c1 := by
  unfold connectedSumCrossings
  ring

theorem connected_sum_with_trivial (c : ℤ) :
    connectedSumCrossings c trivialCrossings = c := by
  unfold connectedSumCrossings trivialCrossings
  ring

theorem trefoil_plus_figure_eight_crossings :
    connectedSumCrossings trefoilCrossings figureEightCrossings = 7 := by
  unfold connectedSumCrossings trefoilCrossings figureEightCrossings
  norm_num

theorem two_pi9_exact :
    2 * PI9_Q = 512 / 81 := by
  unfold PI9_Q
  norm_num

theorem connected_sum_trivial_left (c : ℤ) :
    connectedSumCrossings trivialCrossings c = c := by
  unfold connectedSumCrossings trivialCrossings
  ring

theorem hopf_plus_borromean_crossings :
    connectedSumCrossings hopfCrossings borromeanCrossings = 8 := by
  unfold connectedSumCrossings hopfCrossings borromeanCrossings
  norm_num

theorem trefoil_plus_figure_eight_genus :
    trefoilGenus + figureEightGenus = 2 := by
  unfold trefoilGenus figureEightGenus
  norm_num

end CanonBase9.KnotTheory

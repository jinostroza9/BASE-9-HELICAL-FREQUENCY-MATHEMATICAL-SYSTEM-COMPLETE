import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.MeasureTheory

def PHI9_Q : ℚ := 16 / 9

def lebesgueIntervalMeasure (a b : ℚ) : ℚ :=
  b - a

def diracIndicatorMeasure (belongs : Bool) : ℚ :=
  if belongs then 1 else 0

def simpleIntegralTerm (a muA : ℚ) : ℚ :=
  a * muA

theorem empty_lebesgue_measure (a : ℚ) :
    lebesgueIntervalMeasure a a = 0 := by
  unfold lebesgueIntervalMeasure
  ring

theorem antisymmetric_lebesgue_measure (a b : ℚ) :
    lebesgueIntervalMeasure a b = -lebesgueIntervalMeasure b a := by
  unfold lebesgueIntervalMeasure
  ring

theorem simple_term_commutative (a muA : ℚ) :
    simpleIntegralTerm a muA = simpleIntegralTerm muA a := by
  unfold simpleIntegralTerm
  ring

theorem zero_measure_simple_term (a : ℚ) :
    simpleIntegralTerm a 0 = 0 := by
  unfold simpleIntegralTerm
  ring

theorem dirac_indicator_true :
    diracIndicatorMeasure true = 1 := by
  unfold diracIndicatorMeasure
  rfl

theorem dirac_indicator_false :
    diracIndicatorMeasure false = 0 := by
  unfold diracIndicatorMeasure
  rfl

theorem interval_measure_from_zero_phi9 :
    lebesgueIntervalMeasure 0 PHI9_Q = 16 / 9 := by
  unfold lebesgueIntervalMeasure PHI9_Q
  norm_num

end CanonBase9.MeasureTheory

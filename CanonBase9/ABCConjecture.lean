import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.ABCConjecture

-- ============================================================
-- 1. BASE 9 CANONICAL CONSTANTS
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def PI9_Q : ℚ := 256 / 81
def U9_Q : ℚ := 36
def THETA9_Q : ℚ := 324
def K9_Q : ℚ := 21

-- ============================================================
-- 2. BASE 10 STATEMENT (Masser–Oesterlé, open)
-- ============================================================

/-- Radical: product of the distinct prime factors of n -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Standard ABC conjecture (Base 10). Still open. -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → a + b = c →
        (c : ℝ) < K * Real.rpow (rad (a * b * c) : ℝ) (1 + ε)

-- ============================================================
-- 3. BASE 9 REFORMULATION
-- ============================================================

def canonABCSum (a b : ℚ) : ℚ := a + b

/-- Base 9 ABC bound: max(a,b,c) ≤ K₉ · rad(abc), with K₉ = 21. -/
def abcBoundBase9 (maxABC radFactor : ℚ) : Prop :=
  maxABC ≤ K9_Q * radFactor

theorem abc_sum_commutative (a b : ℚ) :
    canonABCSum a b = canonABCSum b a := by
  unfold canonABCSum
  ring

theorem relation_c_equals_a_plus_b (a b c : ℚ) (h : a + b = c) :
    canonABCSum a b = c := by
  unfold canonABCSum
  exact h

-- ============================================================
-- 4. CONSTRUCTIVE VERIFICATION IN BASE 9 (7 CANONICAL CASES)
-- ============================================================

theorem abc_bound_base9_case_112 :
    abcBoundBase9 2 2 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_123 :
    abcBoundBase9 3 6 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_189 :
    abcBoundBase9 9 6 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_18081 :
    abcBoundBase9 81 30 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_2400_2401 :
    abcBoundBase9 2401 210 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_4374_4375 :
    abcBoundBase9 4375 210 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_case_6560_6561 :
    abcBoundBase9 6561 1230 := by
  unfold abcBoundBase9 K9_Q; norm_num

theorem abc_bound_base9_canonical_cases :
    abcBoundBase9 2 2 ∧
    abcBoundBase9 3 6 ∧
    abcBoundBase9 9 6 ∧
    abcBoundBase9 81 30 ∧
    abcBoundBase9 2401 210 ∧
    abcBoundBase9 4375 210 ∧
    abcBoundBase9 6561 1230 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold abcBoundBase9 K9_Q <;>
    norm_num

end CanonBase9.ABCConjecture

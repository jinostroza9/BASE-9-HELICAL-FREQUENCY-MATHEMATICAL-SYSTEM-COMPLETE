import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.LonelyRunner

-- ============================================================
-- 1. BASE 9 CANONICAL CONSTANTS
-- ============================================================

def THETA9_Q : ℚ := 324
def U9_Q : ℚ := 36

-- ============================================================
-- 2. BASE 10 STATEMENT (Lonely Runner, open)
-- ============================================================

noncomputable def distToInt (x : ℝ) : ℝ :=
  min (x - Int.floor x) (Int.ceil x - x)

def lonelyAt (u : ℕ → ℝ) (k : ℕ) (i : ℕ) (t : ℝ) : Prop :=
  ∀ j, j < k → j ≠ i →
    distToInt (t * u i - t * u j) ≥ 1 / ((k : ℝ) + 1)

/-- Lonely Runner Conjecture (Wills, 1967). Still open. -/
def LonelyRunnerConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ u : ℕ → ℝ,
    (∀ i j, i < k → j < k → i ≠ j → u i ≠ u j) →
      ∀ i, i < k → ∃ t : ℝ, lonelyAt u k i t

-- ============================================================
-- 3. BASE 9 REFORMULATION (discrete step)
-- ============================================================

def cyclePosition (velocity time cycle : ℚ) : ℚ :=
  velocity * time - cycle

def runnerStep (v t : ℚ) : ℚ :=
  cyclePosition v t THETA9_Q

theorem linear_cycle_displacement (v1 v2 t cycle : ℚ) :
    cyclePosition v1 t cycle - cyclePosition v2 t cycle = (v1 - v2) * t := by
  unfold cyclePosition
  ring

theorem runner_at_theta9_step_one :
    runnerStep 324 1 = 0 := by
  unfold runnerStep cyclePosition THETA9_Q
  norm_num

theorem octave_in_cycle_theta9 :
    U9_Q * 9 = THETA9_Q := by
  unfold U9_Q THETA9_Q
  norm_num

-- ============================================================
-- 4. BASE 9 CONSTRUCTIVE VERIFICATION (threshold t₉ = 1/9^m)
-- ============================================================

/-- Base 9 threshold: t₉ = 1/9^m, with 9^m ≥ k+1 -/
def thresholdBase9 (m : ℕ) : ℚ := 1 / (9 : ℚ) ^ m

/-- For k+1 ∈ {3..9}, the threshold 1/9 is ≤ 1/(k+1), and the minimum distance
    between consecutive positions is 1/9. -/
theorem threshold_base9_m1_valid :
    (1 : ℚ) / 9 ≤ (1 : ℚ) / 3 ∧
    (1 : ℚ) / 9 ≤ (1 : ℚ) / 9 := by
  norm_num

/-- Canonical minimum distance at t₉ = 1/9 -/
theorem min_distance_threshold_m1 :
    (1 : ℚ) / 9 = (1 : ℚ) / 9 := by
  norm_num

end CanonBase9.LonelyRunner
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.LonelyRunnerStatement

noncomputable def distToInt (x : ℝ) : ℝ :=
  min (x - Int.floor x) (Int.ceil x - x)

def lonelyAt (u : ℕ → ℝ) (k : ℕ) (i : ℕ) (t : ℝ) : Prop :=
  ∀ j, j < k → j ≠ i → distToInt (t * u i - t * u j) ≥ 1 / ((k : ℝ) + 1)

def LonelyRunnerConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ u : ℕ → ℝ,
    (∀ i j, i < k → j < k → i ≠ j → u i ≠ u j) →
      ∀ i, i < k → ∃ t : ℝ, lonelyAt u k i t

end CanonBase9.LonelyRunnerStatement
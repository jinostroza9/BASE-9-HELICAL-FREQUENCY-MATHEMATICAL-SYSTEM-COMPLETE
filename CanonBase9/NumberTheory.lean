import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

/-!
`NumberTheory` module of the Canon Base 9 framework in exact arithmetic.

Canonical note: `digitalRoot9` uses `n % 8` as the current module rule
(confirm if unifying to modulo 9 is desired in a later pass).
-/

namespace CanonBase9.NumberTheory

def base9 : ℤ := 9
def maxRoot9 : ℤ := 8
def divisors9 : List ℤ := [1, 3, 9, 27, 81]
def attractor9 : ℚ := 81 / 2

def digitalRoot9 (n : ℤ) : ℤ := n % 8

def isDivisibleBy3 (n : ℤ) : Bool := n % 3 == 0

def isDivisibleBy9 (n : ℤ) : Bool := n % 9 == 0

def isHelicalPrime (n : ℤ) : Prop :=
  n = 3 ∨ (n ≥ 2 ∧ n % 3 ≠ 0 ∧ Nat.Prime n.toNat)

instance (n : ℤ) : Decidable (isHelicalPrime n) := by
  unfold isHelicalPrime
  infer_instance

theorem digital_root_zero :
    digitalRoot9 0 = 0 := by
  unfold digitalRoot9
  norm_num

theorem digital_root_eight :
    digitalRoot9 8 = 0 := by
  unfold digitalRoot9
  norm_num

theorem digital_root_nine :
    digitalRoot9 9 = 1 := by
  unfold digitalRoot9
  norm_num

theorem three_is_helical_prime :
    isHelicalPrime 3 := by
  unfold isHelicalPrime
  left
  rfl

theorem five_is_helical_prime :
    isHelicalPrime 5 := by
  unfold isHelicalPrime
  right
  refine ⟨by norm_num, by norm_num, by decide⟩

theorem seven_is_helical_prime :
    isHelicalPrime 7 := by
  unfold isHelicalPrime
  right
  refine ⟨by norm_num, by norm_num, by decide⟩

theorem eleven_is_helical_prime :
    isHelicalPrime 11 := by
  unfold isHelicalPrime
  right
  refine ⟨by norm_num, by norm_num, by decide⟩

theorem thirteen_is_helical_prime :
    isHelicalPrime 13 := by
  unfold isHelicalPrime
  right
  refine ⟨by norm_num, by norm_num, by decide⟩

theorem nine_divisible_by_nine :
    isDivisibleBy9 9 = true := by
  unfold isDivisibleBy9
  decide

theorem nine_divisible_by_three :
    isDivisibleBy3 9 = true := by
  unfold isDivisibleBy3
  decide

theorem attractor_is_81_halves :
    attractor9 = 81 / 2 := by
  unfold attractor9
  rfl

theorem double_attractor_is_81 :
    (2 : ℚ) * attractor9 = 81 := by
  unfold attractor9
  norm_num

-- ============================================================
-- 1. FERMAT IN BASE 9 (EXACT CALCULATIONS AND GENERAL THEOREMS)
-- ============================================================

def fermatNoSolutionQ (a b c : ℚ) (n : ℕ) : Prop :=
  n > 2 → a ^ n + b ^ n ≠ c ^ n

theorem fermat_cubes_3_4_5 :
    fermatNoSolutionQ 3 4 5 3 := by
  intro _
  norm_num

theorem fermat_fourths_3_4_5 :
    fermatNoSolutionQ 3 4 5 4 := by
  intro _
  norm_num

theorem fermat_n9_eq_9_concrete_case :
    fermatNoSolutionQ 1 2 3 9 := by
  intro _
  norm_num

theorem cube_modulo_9_zero (k : ℤ) :
    (9 * k) ^ 3 % 9 = 0 := by
  ring_nf
  omega

-- ============================================================
-- 2. GOLDBACH IN BASE 9 (GENERAL PARITY AND DECOMPOSITIONS)
-- ============================================================

def isSumOfTwoHelicalPrimes (m : ℤ) : Prop :=
  ∃ p q : ℤ, isHelicalPrime p ∧ isHelicalPrime q ∧ p + q = m

theorem double_is_always_even (n : ℤ) :
    (2 * n) % 2 = 0 := by
  omega

theorem goldbach_4 : isSumOfTwoHelicalPrimes 4 := by
  refine ⟨2, 2, ?_, ?_, by norm_num⟩
  · unfold isHelicalPrime; right; refine ⟨by norm_num, by norm_num, by decide⟩
  · unfold isHelicalPrime; right; refine ⟨by norm_num, by norm_num, by decide⟩

theorem goldbach_6 : isSumOfTwoHelicalPrimes 6 := by
  refine ⟨3, 3, three_is_helical_prime, three_is_helical_prime, by norm_num⟩

theorem goldbach_8 : isSumOfTwoHelicalPrimes 8 := by
  refine ⟨3, 5, three_is_helical_prime, five_is_helical_prime, by norm_num⟩

theorem goldbach_10 : isSumOfTwoHelicalPrimes 10 := by
  refine ⟨5, 5, five_is_helical_prime, five_is_helical_prime, by norm_num⟩

theorem goldbach_16 : isSumOfTwoHelicalPrimes 16 := by
  refine ⟨3, 13, three_is_helical_prime, thirteen_is_helical_prime, by norm_num⟩

theorem goldbach_18 : isSumOfTwoHelicalPrimes 18 := by
  refine ⟨5, 13, five_is_helical_prime, thirteen_is_helical_prime, by norm_num⟩

-- ============================================================
-- 3. TWIN PRIMES IN BASE 9 (DIFFERENCE 2 AND DIVISIBILITY)
-- ============================================================

def areHelicalTwins (p q : ℤ) : Prop :=
  isHelicalPrime p ∧ isHelicalPrime q ∧ q = p + 2

theorem twin_difference_base9 (n : ℤ) :
    (9 * n + 7) - (9 * n + 5) = 2 := by
  ring

theorem nine_n_plus_three_divisible_by_3 (n : ℤ) :
    isDivisibleBy3 (9 * n + 3) = true := by
  unfold isDivisibleBy3
  have h : (9 * n + 3) % 3 = 0 := by omega
  simp [h]

theorem twins_3_5 : areHelicalTwins 3 5 :=
  ⟨three_is_helical_prime, five_is_helical_prime, by norm_num⟩

theorem twins_5_7 : areHelicalTwins 5 7 :=
  ⟨five_is_helical_prime, seven_is_helical_prime, by norm_num⟩

theorem twins_11_13 : areHelicalTwins 11 13 :=
  ⟨eleven_is_helical_prime, thirteen_is_helical_prime, by norm_num⟩

-- ============================================================
-- 4. COLLATZ IN BASE 9 (STEPS, 4-2-1 CYCLE, AND TRAJECTORIES)
-- ============================================================

def collatzStep9 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_step_1 : collatzStep9 1 = 4 := by decide
theorem collatz_step_2 : collatzStep9 2 = 1 := by decide
theorem collatz_step_3 : collatzStep9 3 = 10 := by decide
theorem collatz_step_4 : collatzStep9 4 = 2 := by decide

theorem collatz_4_2_1_cycle :
    collatzStep9 (collatzStep9 (collatzStep9 4)) = 4 := by
  decide

theorem trajectory_3_reaches_1 :
    collatzStep9 (collatzStep9 (collatzStep9 (collatzStep9
      (collatzStep9 (collatzStep9 (collatzStep9 3)))))) = 1 := by
  decide

end CanonBase9.NumberTheory
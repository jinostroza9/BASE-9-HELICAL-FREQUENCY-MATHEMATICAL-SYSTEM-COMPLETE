import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import CanonBase9.ArithmeticTreatise
import CanonBase9.HelicalAlgebra
import CanonBase9.Number

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace CanonBase9.ArithmeticAlgebra

-- ============================================================
-- 0. LEMMA: zpow = powQInt
-- ============================================================

/-- `q ^ k` (zpow) coincides with `powQInt q k`. -/
theorem zpow_eq_powQInt (q : ℚ) (k : ℤ) :
    q ^ k = CanonBase9.HelicalAlgebra.powQInt q k := by
  unfold CanonBase9.HelicalAlgebra.powQInt
  split_ifs with h
  · rw [← zpow_natCast]
    congr 1
    omega
  · have hk' : k = -((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk']
    rw [zpow_neg, zpow_natCast, inv_pow]

/-- `powQInt q k` coincides with `q ^ k` (zpow). -/
theorem powQInt_eq_zpow (q : ℚ) (k : ℤ) :
    CanonBase9.HelicalAlgebra.powQInt q k = q ^ k :=
  (zpow_eq_powQInt q k).symm

-- ============================================================
-- 1. CONVERSION BETWEEN HelicalNumber AND ℚ
-- ============================================================

theorem value_from_integer_power9_powQInt (n : ℤ) :
    CanonBase9.HelicalAlgebra.helicalValue
      (⟨n, 0, 0, 0, 0⟩ : CanonBase9.HelicalAlgebra.HelicalNumber) =
      CanonBase9.HelicalAlgebra.powQInt 9 n := by
  unfold CanonBase9.HelicalAlgebra.helicalValue
  dsimp [CanonBase9.HelicalAlgebra.powQInt]
  dsimp [CanonBase9.HelicalAlgebra.BASE_9]
  simp

theorem value_from_integer_power9 (n : ℤ) :
    CanonBase9.HelicalAlgebra.helicalValue
      (⟨n, 0, 0, 0, 0⟩ : CanonBase9.HelicalAlgebra.HelicalNumber) =
      (9 : ℚ) ^ n := by
  rw [value_from_integer_power9_powQInt]
  exact powQInt_eq_zpow 9 n

theorem value_zero :
    CanonBase9.HelicalAlgebra.helicalValue
      (⟨0, 0, 0, 0, 0⟩ : CanonBase9.HelicalAlgebra.HelicalNumber) = 1 :=
  CanonBase9.HelicalAlgebra.helical_one_value

-- ============================================================
-- 2. EVALBASE9 AND FOLDL
-- ============================================================

theorem evalBase9_eq_foldl (ds : List ℕ) :
    CanonBase9.ArithmeticTreatise.evalBase9 ds =
      ds.foldl (fun a x => a * 9 + x) 0 := by
  cases ds with
  | nil => simp [CanonBase9.ArithmeticTreatise.evalBase9]
  | cons d ds =>
      unfold CanonBase9.ArithmeticTreatise.evalBase9
      simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]

-- ============================================================
-- 3. DIGIT ADDITION AND MULTIPLICATION
-- ============================================================

theorem digit_sum_value (a b : ℕ) :
    let p := CanonBase9.ArithmeticTreatise.addDigits9 a b
    (a : ℚ) + (b : ℚ) = (p.1 : ℚ) * 9 + (p.2 : ℚ) := by
  dsimp only [CanonBase9.ArithmeticTreatise.addDigits9]
  have hdiv : a + b = 9 * ((a + b) / 9) + (a + b) % 9 := by
    have := Nat.div_add_mod (a + b) 9
    linarith
  have h2 : ((a : ℚ) + (b : ℚ)) = ((a + b : ℕ) : ℚ) := by norm_num
  rw [h2]
  conv_lhs => rw [hdiv]
  push_cast
  ring

theorem digit_mult_value (a b : ℕ) :
    let p := CanonBase9.ArithmeticTreatise.multDigits9 a b
    (a : ℚ) * (b : ℚ) = (p.1 : ℚ) * 9 + (p.2 : ℚ) := by
  dsimp only [CanonBase9.ArithmeticTreatise.multDigits9]
  have hdiv : a * b = 9 * (a * b / 9) + (a * b) % 9 := by
    have := Nat.div_add_mod (a * b) 9
    linarith
  have h2 : ((a : ℚ) * (b : ℚ)) = ((a * b : ℕ) : ℚ) := by norm_num
  rw [h2]
  conv_lhs => rw [hdiv]
  push_cast
  ring

-- ============================================================
-- 4. DIGITAL ROOT
-- ============================================================

theorem digital_root_mod8_shifted (a r : ℤ) :
    CanonBase9.ArithmeticTreatise.digitalRootMod8 (9 * a + r) = (a + r) % 8 := by
  unfold CanonBase9.ArithmeticTreatise.digitalRootMod8
  omega

theorem digital_root_mod8_multiple (a : ℤ) :
    CanonBase9.ArithmeticTreatise.digitalRootMod8 (9 * a) = a % 8 := by
  unfold CanonBase9.ArithmeticTreatise.digitalRootMod8
  omega

theorem digital_root_mod8_9 :
    CanonBase9.ArithmeticTreatise.digitalRootMod8 9 = 1 := by
  unfold CanonBase9.ArithmeticTreatise.digitalRootMod8
  norm_num

-- ============================================================
-- 5. DIGIT COMPOSITION
-- ============================================================

theorem evalBase9_singleton (d : ℕ) :
    CanonBase9.ArithmeticTreatise.evalBase9 [d] = d := by
  unfold CanonBase9.ArithmeticTreatise.evalBase9
  simp

theorem evalBase9_nil :
    CanonBase9.ArithmeticTreatise.evalBase9 [] = 0 := by
  unfold CanonBase9.ArithmeticTreatise.evalBase9
  rfl

theorem evalBase9_two (d1 d2 : ℕ) :
    CanonBase9.ArithmeticTreatise.evalBase9 [d1, d2] = d1 * 9 + d2 := by
  unfold CanonBase9.ArithmeticTreatise.evalBase9
  simp

theorem evalBase9_123 :
    CanonBase9.ArithmeticTreatise.evalBase9 [1, 2, 3] = 102 := by
  unfold CanonBase9.ArithmeticTreatise.evalBase9
  norm_num

theorem evalBase9_456 :
    CanonBase9.ArithmeticTreatise.evalBase9 [4, 5, 6] = 375 := by
  unfold CanonBase9.ArithmeticTreatise.evalBase9
  norm_num

-- ============================================================
-- 6. CONNECTION WITH H9 (Number.lean)
-- ============================================================

theorem h9_helicalNumber_coincide_if_e_zero (a b c d : ℤ) :
    CanonBase9.Number.toFraction ⟨a, b, c, d, 0⟩ =
      CanonBase9.HelicalAlgebra.helicalValue
        (⟨a, b, c, d, 0⟩ : CanonBase9.HelicalAlgebra.HelicalNumber) := by
  unfold CanonBase9.Number.toFraction
  unfold CanonBase9.HelicalAlgebra.helicalValue
  unfold CanonBase9.Number.PHI9_Q CanonBase9.Number.PI9_Q
  unfold CanonBase9.Number.T9_Q CanonBase9.Number.E9_Q
  unfold CanonBase9.HelicalAlgebra.PHI9_Q
  unfold CanonBase9.HelicalAlgebra.PI9_Q
  unfold CanonBase9.HelicalAlgebra.T9_Q
  unfold CanonBase9.HelicalAlgebra.N09_Q
  unfold CanonBase9.HelicalAlgebra.BASE_9
  dsimp [CanonBase9.HelicalAlgebra.powQInt]
  rw [zpow_eq_powQInt 9 a, zpow_eq_powQInt (16/9) b,
      zpow_eq_powQInt (256/81) c, zpow_eq_powQInt (1/3) d]
  simp [CanonBase9.HelicalAlgebra.powQInt]

-- ============================================================
-- 7. UNIFICATION THEOREM
-- ============================================================

theorem unified_arithmetic_algebra :
    (∀ ds : List ℕ,
      CanonBase9.ArithmeticTreatise.evalBase9 ds =
        ds.foldl (fun a x => a * 9 + x) 0) ∧
    (∀ a b : ℕ,
      let p := CanonBase9.ArithmeticTreatise.addDigits9 a b
      (a : ℚ) + (b : ℚ) = (p.1 : ℚ) * 9 + (p.2 : ℚ)) ∧
    (∀ a b : ℕ,
      let p := CanonBase9.ArithmeticTreatise.multDigits9 a b
      (a : ℚ) * (b : ℚ) = (p.1 : ℚ) * 9 + (p.2 : ℚ)) ∧
    (∀ a r : ℤ,
      CanonBase9.ArithmeticTreatise.digitalRootMod8 (9 * a + r) = (a + r) % 8) :=
  ⟨evalBase9_eq_foldl, digit_sum_value, digit_mult_value,
   digital_root_mod8_shifted⟩

end CanonBase9.ArithmeticAlgebra

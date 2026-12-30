import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.Finance

def PHI9_Q : ℚ := 16 / 9

def simpleInterest (P r t : ℚ) : ℚ :=
  P * r * t

def compoundInterestNat (P r : ℚ) (n : Nat) : ℚ :=
  P * ((1 + r) ^ n)

def presentValueNat (FV r : ℚ) (t : Nat) : ℚ :=
  FV / ((1 + r) ^ t)

def futureValueNat (PV r : ℚ) (t : Nat) : ℚ :=
  PV * ((1 + r) ^ t)

def capm (riskFree beta marketPremium : ℚ) : ℚ :=
  riskFree + beta * marketPremium

def sharpeRatio (returnRate riskFree deviation : ℚ) : ℚ :=
  (returnRate - riskFree) / deviation

def gordonValuation (D r g : ℚ) : ℚ :=
  D / (r - g)

def priceEarnings (price EPS : ℚ) : ℚ :=
  price / EPS

theorem future_present_inverse_nat (PV r : ℚ) (t : Nat) (h : (1 + r) ^ t ≠ 0) :
    presentValueNat (futureValueNat PV r t) r t = PV := by
  unfold presentValueNat futureValueNat
  field_simp [h]

theorem simple_interest_zero_time (P r : ℚ) :
    simpleInterest P r 0 = 0 := by
  unfold simpleInterest
  ring

theorem capm_beta_zero (rf pm : ℚ) :
    capm rf 0 pm = rf := by
  unfold capm
  ring

theorem gordon_example :
    gordonValuation 3 (1 / 2) (1 / 4) = 12 := by
  unfold gordonValuation
  norm_num

theorem compound_interest_zero_periods (P r : ℚ) :
    compoundInterestNat P r 0 = P := by
  unfold compoundInterestNat
  simp

theorem sharpe_ratio_zero_excess (rf dev : ℚ) (hdev : dev ≠ 0) :
    sharpeRatio rf rf dev = 0 := by
  unfold sharpeRatio
  field_simp [hdev]
  ring

theorem price_earnings_unit_eps (price : ℚ) :
    priceEarnings price 1 = price := by
  unfold priceEarnings
  norm_num

end CanonBase9.Finance

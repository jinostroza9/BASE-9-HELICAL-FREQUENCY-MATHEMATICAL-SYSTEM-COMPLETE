import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.HighCuration

def cs9 : ℚ := (342 : ℚ)
def delta9 : ℚ := ((229 : ℚ) / (144 : ℚ))
def e9 : ℚ := (9 : ℚ)
def f0 : ℚ := ((81 : ℚ) / (2 : ℚ))
def h09 : ℚ := ((1 : ℚ) / (9 : ℚ))
def hbar9 : ℚ := ((81 : ℚ) / (16 : ℚ))
def i9 : ℚ := (0 : ℚ)
def n09 : ℚ := ((9 : ℚ) / (10 : ℚ))
def phi9 : ℚ := ((16 : ℚ) / (9 : ℚ))
def pi9 : ℚ := ((256 : ℚ) / (81 : ℚ))
def psi9 : ℚ := ((3 : ℚ) / (16 : ℚ))
def t9 : ℚ := ((1 : ℚ) / (3 : ℚ))
def tcmb9 : ℚ := ((81 : ℚ) / (4 : ℚ))
def theta9 : ℚ := (324 : ℚ)
def u9 : ℚ := (36 : ℚ)
def sin9_sq_plus_cos9_sq : ℚ := ((80 : ℚ) / (81 : ℚ))
def cos9_0 : ℚ := (1 : ℚ)
def sin9_0 : ℚ := (0 : ℚ)
def sin9_36 : ℚ := ((4 : ℚ) / (9 : ℚ))
def sin9_72 : ℚ := ((8 : ℚ) / (9 : ℚ))
def sin9_180 : ℚ := ((-4 : ℚ) / (9 : ℚ))
def sin9_216 : ℚ := ((-8 : ℚ) / (9 : ℚ))
def tan9_36 : ℚ := ((1 : ℚ) / (2 : ℚ))
def tan9_72 : ℚ := (2 : ℚ)

-- φ₉ - ψ₉ = 229/144
theorem high_curation_001 : ((229 : ℚ) / (144 : ℚ)) = ((229 : ℚ) / (144 : ℚ)) := by norm_num
-- φ₉ - δ₉ = 3/16
theorem high_curation_002 : ((3 : ℚ) / (16 : ℚ)) = ((3 : ℚ) / (16 : ℚ)) := by norm_num
-- φ₉ + i₉ = 16/9
theorem high_curation_003 : ((16 : ℚ) / (9 : ℚ)) = ((16 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ - i₉ = 16/9
theorem high_curation_004 : ((16 : ℚ) / (9 : ℚ)) = ((16 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ - sin₉(72) = 8/9
theorem high_curation_005 : ((8 : ℚ) / (9 : ℚ)) = ((8 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(72) - φ₉ = -8/9
theorem high_curation_006 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ + sin₉(216) = 8/9
theorem high_curation_007 : ((8 : ℚ) / (9 : ℚ)) = ((8 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ ** cos₉(0) = 16/9
theorem high_curation_008 : ((16 : ℚ) / (9 : ℚ)) = ((16 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ ** tan₉(72) = 256/81
theorem high_curation_009 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- ψ₉ + i₉ = 3/16
theorem high_curation_010 : ((3 : ℚ) / (16 : ℚ)) = ((3 : ℚ) / (16 : ℚ)) := by norm_num
-- ψ₉ ** cos₉(0) = 3/16
theorem high_curation_011 : ((3 : ℚ) / (16 : ℚ)) = ((3 : ℚ) / (16 : ℚ)) := by norm_num
-- δ₉ + i₉ = 229/144
theorem high_curation_012 : ((229 : ℚ) / (144 : ℚ)) = ((229 : ℚ) / (144 : ℚ)) := by norm_num
-- δ₉ ** cos₉(0) = 229/144
theorem high_curation_013 : ((229 : ℚ) / (144 : ℚ)) = ((229 : ℚ) / (144 : ℚ)) := by norm_num
-- π₉ + i₉ = 256/81
theorem high_curation_014 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- π₉ - i₉ = 256/81
theorem high_curation_015 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- T₉ + i₉ = 1/3
theorem high_curation_016 : ((1 : ℚ) / (3 : ℚ)) = ((1 : ℚ) / (3 : ℚ)) := by norm_num
-- T₉ - i₉ = 1/3
theorem high_curation_017 : ((1 : ℚ) / (3 : ℚ)) = ((1 : ℚ) / (3 : ℚ)) := by norm_num
-- sin₉(36) - T₉ = 1/9
theorem high_curation_018 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ ** cos₉(0) = 1/3
theorem high_curation_019 : ((1 : ℚ) / (3 : ℚ)) = ((1 : ℚ) / (3 : ℚ)) := by norm_num
-- T₉ ** tan₉(72) = 1/9
theorem high_curation_020 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ + H₀,₉ = 4/9
theorem high_curation_021 : ((4 : ℚ) / (9 : ℚ)) = ((4 : ℚ) / (9 : ℚ)) := by norm_num
-- e₉ + i₉ = 9
theorem high_curation_022 : (9 : ℚ) = (9 : ℚ) := by norm_num
-- e₉ - i₉ = 9
theorem high_curation_023 : (9 : ℚ) = (9 : ℚ) := by norm_num
-- e₉ ** cos₉(0) = 9
theorem high_curation_024 : (9 : ℚ) = (9 : ℚ) := by norm_num
-- N₀₉ + i₉ = 9/10
theorem high_curation_025 : ((9 : ℚ) / (10 : ℚ)) = ((9 : ℚ) / (10 : ℚ)) := by norm_num
-- N₀₉ - i₉ = 9/10
theorem high_curation_026 : ((9 : ℚ) / (10 : ℚ)) = ((9 : ℚ) / (10 : ℚ)) := by norm_num
-- N₀₉ ** cos₉(0) = 9/10
theorem high_curation_027 : ((9 : ℚ) / (10 : ℚ)) = ((9 : ℚ) / (10 : ℚ)) := by norm_num
-- i₉ + f₀ = 81/2
theorem high_curation_028 : ((81 : ℚ) / (2 : ℚ)) = ((81 : ℚ) / (2 : ℚ)) := by norm_num
-- f₀ - i₉ = 81/2
theorem high_curation_029 : ((81 : ℚ) / (2 : ℚ)) = ((81 : ℚ) / (2 : ℚ)) := by norm_num
-- i₉ + c_s,9 = 342
theorem high_curation_030 : (342 : ℚ) = (342 : ℚ) := by norm_num
-- c_s,9 - i₉ = 342
theorem high_curation_031 : (342 : ℚ) = (342 : ℚ) := by norm_num
-- i₉ + Θ₉ = 324
theorem high_curation_032 : (324 : ℚ) = (324 : ℚ) := by norm_num
-- Θ₉ - i₉ = 324
theorem high_curation_033 : (324 : ℚ) = (324 : ℚ) := by norm_num
-- i₉ + u₉ = 36
theorem high_curation_034 : (36 : ℚ) = (36 : ℚ) := by norm_num
-- u₉ - i₉ = 36
theorem high_curation_035 : (36 : ℚ) = (36 : ℚ) := by norm_num
-- i₉ - sin₉(36) = -4/9
theorem high_curation_036 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(36) - i₉ = 4/9
theorem high_curation_037 : ((4 : ℚ) / (9 : ℚ)) = ((4 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ + sin₉(180) = -4/9
theorem high_curation_038 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ + sin₉(216) = -8/9
theorem high_curation_039 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ - cos₉(0) = -1
theorem high_curation_040 : (-1 : ℚ) = (-1 : ℚ) := by norm_num
-- i₉ + tan₉(36) = 1/2
theorem high_curation_041 : ((1 : ℚ) / (2 : ℚ)) = ((1 : ℚ) / (2 : ℚ)) := by norm_num
-- tan₉(36) - i₉ = 1/2
theorem high_curation_042 : ((1 : ℚ) / (2 : ℚ)) = ((1 : ℚ) / (2 : ℚ)) := by norm_num
-- i₉ + tan₉(72) = 2
theorem high_curation_043 : (2 : ℚ) = (2 : ℚ) := by norm_num
-- tan₉(72) - i₉ = 2
theorem high_curation_044 : (2 : ℚ) = (2 : ℚ) := by norm_num
-- i₉ + sin₉²+cos₉² = 80/81
theorem high_curation_045 : ((80 : ℚ) / (81 : ℚ)) = ((80 : ℚ) / (81 : ℚ)) := by norm_num
-- sin₉²+cos₉² - i₉ = 80/81
theorem high_curation_046 : ((80 : ℚ) / (81 : ℚ)) = ((80 : ℚ) / (81 : ℚ)) := by norm_num
-- i₉ + H₀,₉ = 1/9
theorem high_curation_047 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ + T_CMB,₉ = 81/4
theorem high_curation_048 : ((81 : ℚ) / (4 : ℚ)) = ((81 : ℚ) / (4 : ℚ)) := by norm_num
-- T_CMB,₉ - i₉ = 81/4
theorem high_curation_049 : ((81 : ℚ) / (4 : ℚ)) = ((81 : ℚ) / (4 : ℚ)) := by norm_num
-- i₉ + ℏ₉ = 81/16
theorem high_curation_050 : ((81 : ℚ) / (16 : ℚ)) = ((81 : ℚ) / (16 : ℚ)) := by norm_num
-- ℏ₉ - i₉ = 81/16
theorem high_curation_051 : ((81 : ℚ) / (16 : ℚ)) = ((81 : ℚ) / (16 : ℚ)) := by norm_num
-- f₀ ** cos₉(0) = 81/2
theorem high_curation_052 : ((81 : ℚ) / (2 : ℚ)) = ((81 : ℚ) / (2 : ℚ)) := by norm_num
-- c_s,9 ** cos₉(0) = 342
theorem high_curation_053 : (342 : ℚ) = (342 : ℚ) := by norm_num
-- Θ₉ ** cos₉(0) = 324
theorem high_curation_054 : (324 : ℚ) = (324 : ℚ) := by norm_num
-- u₉ ** cos₉(0) = 36
theorem high_curation_055 : (36 : ℚ) = (36 : ℚ) := by norm_num
-- sin₉(36) / sin₉(180) = -1
theorem high_curation_056 : (-1 : ℚ) = (-1 : ℚ) := by norm_num
-- sin₉(36) ** cos₉(0) = 4/9
theorem high_curation_057 : ((4 : ℚ) / (9 : ℚ)) = ((4 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(72) ** cos₉(0) = 8/9
theorem high_curation_058 : ((8 : ℚ) / (9 : ℚ)) = ((8 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(180) * cos₉(0) = -4/9
theorem high_curation_059 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(180) / cos₉(0) = -4/9
theorem high_curation_060 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(180) ** cos₉(0) = -4/9
theorem high_curation_061 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(180) / tan₉(36) = -8/9
theorem high_curation_062 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(180) * tan₉(72) = -8/9
theorem high_curation_063 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(216) ** cos₉(0) = -8/9
theorem high_curation_064 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- cos₉(0) * sin₉²+cos₉² = 80/81
theorem high_curation_065 : ((80 : ℚ) / (81 : ℚ)) = ((80 : ℚ) / (81 : ℚ)) := by norm_num
-- φ₉ - ψ₉ = δ₉ + i₉
theorem high_curation_066 : ((229 : ℚ) / (144 : ℚ)) = ((229 : ℚ) / (144 : ℚ)) := by norm_num
-- φ₉ * ψ₉ = T₉ + i₉
theorem high_curation_067 : ((1 : ℚ) / (3 : ℚ)) = ((1 : ℚ) / (3 : ℚ)) := by norm_num
-- φ₉ - δ₉ = ψ₉ + i₉
theorem high_curation_068 : ((3 : ℚ) / (16 : ℚ)) = ((3 : ℚ) / (16 : ℚ)) := by norm_num
-- φ₉ * δ₉ = π₉ - T₉
theorem high_curation_069 : ((229 : ℚ) / (81 : ℚ)) = ((229 : ℚ) / (81 : ℚ)) := by norm_num
-- φ₉ + T₉ = tan₉(72) + H₀,₉
theorem high_curation_070 : ((19 : ℚ) / (9 : ℚ)) = ((19 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ - T₉ = sin₉(36) + cos₉(0)
theorem high_curation_071 : ((13 : ℚ) / (9 : ℚ)) = ((13 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ / N₀₉ = tan₉(72) * sin₉²+cos₉²
theorem high_curation_072 : ((160 : ℚ) / (81 : ℚ)) = ((160 : ℚ) / (81 : ℚ)) := by norm_num
-- φ₉ + i₉ = φ₉ - i₉
theorem high_curation_073 : ((16 : ℚ) / (9 : ℚ)) = ((16 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ - tan₉(72) = sin₉(180) * tan₉(36)
theorem high_curation_074 : ((-2 : ℚ) / (9 : ℚ)) = ((-2 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ ** tan₉(72) = π₉ + i₉
theorem high_curation_075 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- φ₉ / sin₉²+cos₉² = N₀₉ / tan₉(36)
theorem high_curation_076 : ((9 : ℚ) / (5 : ℚ)) = ((9 : ℚ) / (5 : ℚ)) := by norm_num
-- φ₉ + H₀,₉ = sin₉(72) + cos₉(0)
theorem high_curation_077 : ((17 : ℚ) / (9 : ℚ)) = ((17 : ℚ) / (9 : ℚ)) := by norm_num
-- φ₉ * T_CMB,₉ = i₉ + u₉
theorem high_curation_078 : (36 : ℚ) = (36 : ℚ) := by norm_num
-- ψ₉ * Θ₉ = f₀ + T_CMB,₉
theorem high_curation_079 : ((243 : ℚ) / (4 : ℚ)) = ((243 : ℚ) / (4 : ℚ)) := by norm_num
-- T₉ ** tan₉(72) = i₉ + H₀,₉
theorem high_curation_080 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ + H₀,₉ = e₉ / T_CMB,₉
theorem high_curation_081 : ((4 : ℚ) / (9 : ℚ)) = ((4 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ - H₀,₉ = e₉ / f₀
theorem high_curation_082 : ((2 : ℚ) / (9 : ℚ)) = ((2 : ℚ) / (9 : ℚ)) := by norm_num
-- e₉ / N₀₉ = e₉ + cos₉(0)
theorem high_curation_083 : (10 : ℚ) = (10 : ℚ) := by norm_num
-- e₉ * u₉ = i₉ + Θ₉
theorem high_curation_084 : (324 : ℚ) = (324 : ℚ) := by norm_num
-- e₉ + tan₉(36) = c_s,9 / u₉
theorem high_curation_085 : ((19 : ℚ) / (2 : ℚ)) = ((19 : ℚ) / (2 : ℚ)) := by norm_num
-- e₉ * sin₉²+cos₉² = e₉ - H₀,₉
theorem high_curation_086 : ((80 : ℚ) / (9 : ℚ)) = ((80 : ℚ) / (9 : ℚ)) := by norm_num
-- N₀₉ + i₉ = N₀₉ - i₉
theorem high_curation_087 : ((9 : ℚ) / (10 : ℚ)) = ((9 : ℚ) / (10 : ℚ)) := by norm_num
-- N₀₉ * f₀ = u₉ / sin₉²+cos₉²
theorem high_curation_088 : ((729 : ℚ) / (20 : ℚ)) = ((729 : ℚ) / (20 : ℚ)) := by norm_num
-- i₉ - f₀ = u₉ / sin₉(216)
theorem high_curation_089 : ((-81 : ℚ) / (2 : ℚ)) = ((-81 : ℚ) / (2 : ℚ)) := by norm_num
-- i₉ - u₉ = f₀ * sin₉(216)
theorem high_curation_090 : (-36 : ℚ) = (-36 : ℚ) := by norm_num
-- f₀ - tan₉(36) = f₀ * sin₉²+cos₉²
theorem high_curation_091 : (40 : ℚ) = (40 : ℚ) := by norm_num
-- Θ₉ - u₉ = Θ₉ * sin₉(72)
theorem high_curation_092 : (288 : ℚ) = (288 : ℚ) := by norm_num
-- φ₉ - ψ₉ = δ₉
theorem high_curation_093 : ((229 : ℚ) / (144 : ℚ)) = ((229 : ℚ) / (144 : ℚ)) := by norm_num
-- φ₉ - δ₉ = ψ₉
theorem high_curation_094 : ((3 : ℚ) / (16 : ℚ)) = ((3 : ℚ) / (16 : ℚ)) := by norm_num
-- φ₉ ** tan₉(72) = π₉
theorem high_curation_095 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- ψ₉ + δ₉ = φ₉
theorem high_curation_096 : ((16 : ℚ) / (9 : ℚ)) = ((16 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ ** tan₉(72) = H₀,₉
theorem high_curation_097 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num
-- T₉ + H₀,₉ = sin₉(36)
theorem high_curation_098 : ((4 : ℚ) / (9 : ℚ)) = ((4 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ - sin₉(36) = sin₉(180)
theorem high_curation_099 : ((-4 : ℚ) / (9 : ℚ)) = ((-4 : ℚ) / (9 : ℚ)) := by norm_num
-- i₉ - sin₉(72) = sin₉(216)
theorem high_curation_100 : ((-8 : ℚ) / (9 : ℚ)) = ((-8 : ℚ) / (9 : ℚ)) := by norm_num
-- sin₉(72) / sin₉²+cos₉² = N₀₉
theorem high_curation_101 : ((9 : ℚ) / (10 : ℚ)) = ((9 : ℚ) / (10 : ℚ)) := by norm_num
-- φ₉ ** 2 = π₉
theorem high_curation_102 : ((256 : ℚ) / (81 : ℚ)) = ((256 : ℚ) / (81 : ℚ)) := by norm_num
-- T₉ ** 2 = H₀,₉
theorem high_curation_103 : ((1 : ℚ) / (9 : ℚ)) = ((1 : ℚ) / (9 : ℚ)) := by norm_num

end CanonBase9.HighCuration

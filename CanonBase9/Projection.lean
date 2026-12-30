import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false

namespace CanonBase9.Projection

-- ============================================================
-- 1. CANONICAL CONSTANTS
-- ============================================================

def PHI9_Q : ℚ := 16 / 9
def Z_BACKUP_Q : ℚ := 1 / 100

-- ============================================================
-- 2. FUNCTIONS
-- ============================================================

def effectiveZ (z : ℚ) : ℚ :=
  if z = 0 then Z_BACKUP_Q else z

def projectScreen (x y z aspect : ℚ) : ℚ × ℚ :=
  let ze := effectiveZ z
  ((x / ze) * aspect, y / ze)

def projectCanon (x y z : ℚ) : ℚ × ℚ :=
  projectScreen x y z PHI9_Q

-- ============================================================
-- 3. ORIGINAL THEOREMS
-- ============================================================

theorem effective_z_nonzero_at_zero :
    effectiveZ 0 = 1 / 100 := by
  unfold effectiveZ Z_BACKUP_Q
  simp

theorem project_origin_at_zero (z aspect : ℚ) :
    projectScreen 0 0 z aspect = (0, 0) := by
  unfold projectScreen
  simp

theorem project_canon_uses_phi9 (x y z : ℚ) :
    projectCanon x y z = projectScreen x y z PHI9_Q := by
  rfl

theorem aspect_relation_x (x y z aspect : ℚ) (hze : effectiveZ z ≠ 0) :
    (projectScreen x y z aspect).1 * effectiveZ z = x * aspect := by
  unfold projectScreen
  dsimp
  field_simp [hze]

-- ============================================================
-- 4. EXTENSIONS: effectiveZ
-- ============================================================

theorem effective_z_nonzero (z : ℚ) (hz : z ≠ 0) :
    effectiveZ z = z := by
  unfold effectiveZ
  simp [hz]

theorem effective_z_backup :
    effectiveZ Z_BACKUP_Q = Z_BACKUP_Q := by
  unfold effectiveZ Z_BACKUP_Q
  norm_num

theorem effective_z_never_zero (z : ℚ) :
    effectiveZ z ≠ 0 := by
  unfold effectiveZ Z_BACKUP_Q
  by_cases h : z = 0
  · simp [h]
  · simp [h]

-- ============================================================
-- 5. EXTENSIONS: PROJECTION IN CONCRETE CASES
-- ============================================================

theorem project_x_zero (y z aspect : ℚ) :
    projectScreen 0 y z aspect = (0, y / effectiveZ z) := by
  unfold projectScreen
  simp

theorem project_y_zero (x z aspect : ℚ) :
    projectScreen x 0 z aspect = ((x / effectiveZ z) * aspect, 0) := by
  unfold projectScreen
  simp

theorem project_z_zero (x y aspect : ℚ) :
    projectScreen x y 0 aspect = (x * 100 * aspect, y * 100) := by
  unfold projectScreen effectiveZ Z_BACKUP_Q
  simp

theorem project_aspect_one (x y z : ℚ) :
    projectScreen x y z 1 = (x / effectiveZ z, y / effectiveZ z) := by
  unfold projectScreen
  simp

theorem project_canon_z_zero (x y : ℚ) :
    projectCanon x y 0 = (x * 1600 / 9, y * 100) := by
  unfold projectCanon projectScreen effectiveZ Z_BACKUP_Q PHI9_Q
  simp
  ring_nf

-- ============================================================
-- 6. EXTENSIONS: ASPECT RELATIONS
-- ============================================================

theorem aspect_relation_y (x y z aspect : ℚ) (hze : effectiveZ z ≠ 0) :
    (projectScreen x y z aspect).2 * effectiveZ z = y := by
  unfold projectScreen
  dsimp
  field_simp [hze]

theorem project_scale (k x y z aspect : ℚ) :
    projectScreen (k * x) (k * y) z aspect =
      (k * (projectScreen x y z aspect).1,
       k * (projectScreen x y z aspect).2) := by
  unfold projectScreen
  dsimp
  ring_nf

theorem project_aspect_factor (x y z aspect : ℚ) :
    (projectScreen x y z aspect).1 =
      aspect * (projectScreen x y z 1).1 := by
  unfold projectScreen
  dsimp
  ring_nf

-- ============================================================
-- 7. EXTENSIONS: CONNECTION WITH PHI9
-- ============================================================

theorem project_canon_component_x (x y z : ℚ) :
    (projectCanon x y z).1 =
      PHI9_Q * (projectScreen x y z 1).1 := by
  unfold projectCanon
  exact project_aspect_factor x y z PHI9_Q

theorem project_canon_component_y (x y z : ℚ) :
    (projectCanon x y z).2 =
      (projectScreen x y z 1).2 := by
  unfold projectCanon
  simp [projectScreen]

theorem project_canon_origin (z : ℚ) :
    projectCanon 0 0 z = (0, 0) := by
  unfold projectCanon
  exact project_origin_at_zero z PHI9_Q

-- ============================================================
-- 8. EXTENSIONS: ORDER BOUNDS
-- ============================================================

theorem Z_BACKUP_pos : 0 < Z_BACKUP_Q := by
  unfold Z_BACKUP_Q
  norm_num

theorem PHI9_pos : 0 < PHI9_Q := by
  unfold PHI9_Q
  norm_num

theorem effective_z_positive (z : ℚ) (hz : 0 < z) :
    0 < effectiveZ z := by
  unfold effectiveZ
  split_ifs with h
  · norm_num [Z_BACKUP_Q]
  · exact hz

end CanonBase9.Projection
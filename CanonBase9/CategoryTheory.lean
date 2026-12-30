import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.docString false
set_option linter.style.whitespace false




namespace CanonBase9.CategoryTheory

structure SimpleCategory (Obj : Type) (Mor : Obj → Obj → Type) where
  idMor : (a : Obj) → Mor a a
  compMor : {a b c : Obj} → Mor b c → Mor a b → Mor a c
  id_comp : {a b : Obj} → (f : Mor a b) → compMor (idMor b) f = f
  comp_id : {a b : Obj} → (f : Mor a b) → compMor f (idMor a) = f

structure SimpleFunctor {ObjC ObjD : Type} {MorC : ObjC → ObjC → Type} {MorD : ObjD → ObjD → Type}
    (C : SimpleCategory ObjC MorC) (D : SimpleCategory ObjD MorD) where
  mapObj : ObjC → ObjD
  mapMor : {a b : ObjC} → MorC a b → MorD (mapObj a) (mapObj b)
  map_id : (a : ObjC) → mapMor (C.idMor a) = D.idMor (mapObj a)
  map_comp : {a b c : ObjC} → (g : MorC b c) → (f : MorC a b) →
    mapMor (C.compMor g f) = D.compMor (mapMor g) (mapMor f)

def identityFunctor {Obj : Type} {Mor : Obj → Obj → Type}
    (C : SimpleCategory Obj Mor) : SimpleFunctor C C where
  mapObj := fun x => x
  mapMor := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def categoricalProductQ (a b : ℚ) : ℚ × ℚ :=
  (a, b)

def categoricalCoproductQ (a b : ℚ) : ℚ × ℚ :=
  (a, b)

theorem identity_applies_object {Obj : Type} {Mor : Obj → Obj → Type}
    (C : SimpleCategory Obj Mor) (x : Obj) :
    (identityFunctor C).mapObj x = x := by
  rfl

theorem identity_applies_morphism {Obj : Type} {Mor : Obj → Obj → Type}
    (C : SimpleCategory Obj Mor) {a b : Obj} (f : Mor a b) :
    (identityFunctor C).mapMor f = f := by
  rfl

theorem product_first_coord (a b : ℚ) :
    (categoricalProductQ a b).1 = a := by
  rfl

theorem product_second_coord (a b : ℚ) :
    (categoricalProductQ a b).2 = b := by
  rfl

theorem coproduct_first_coord (a b : ℚ) :
    (categoricalCoproductQ a b).1 = a := by
  rfl

theorem coproduct_second_coord (a b : ℚ) :
    (categoricalCoproductQ a b).2 = b := by
  rfl

theorem product_equals_coproduct_q (a b : ℚ) :
    categoricalProductQ a b = categoricalCoproductQ a b := by
  rfl

end CanonBase9.CategoryTheory

import Mathlib

open CategoryTheory MonoidalCategory Opposite

namespace CoherentCurrying

variable {C : Type*} [Category C] [MonoidalCategory C] (S : Cᵒᵖ ⥤ C)

/-- Hom-set bijections natural in each of the three objects. -/
structure NaturalData where
  curry (X Y Z : C) : (X ⊗ Y ⟶ S.obj (op Z)) ≃ (X ⟶ S.obj (op (Y ⊗ Z)))
  first {X X' Y Z : C} (g : X' ⟶ X) (f : X ⊗ Y ⟶ S.obj (op Z)) :
    curry X' Y Z ((g ▷ Y) ≫ f) = g ≫ curry X Y Z f
  middle {X Y Y' Z : C} (g : Y' ⟶ Y) (f : X ⊗ Y ⟶ S.obj (op Z)) :
    curry X Y' Z ((X ◁ g) ≫ f) = curry X Y Z f ≫ S.map (g ▷ Z).op
  last {X Y Z Z' : C} (g : Z' ⟶ Z) (f : X ⊗ Y ⟶ S.obj (op Z)) :
    curry X Y Z' (f ≫ S.map g.op) = curry X Y Z f ≫ S.map (Y ◁ g).op

/-- Two successive applications agree with moving a tensor product in one step. -/
structure Data extends NaturalData S where
  stages {X Y Z T : C} (f : (X ⊗ Y) ⊗ Z ⟶ S.obj (op T)) :
    curry X Y (Z ⊗ T) (curry (X ⊗ Y) Z T f) =
    curry X (Y ⊗ Z) T ((α_ X Y Z).inv ≫ f) ≫ S.map (α_ Y Z T).inv.op

variable {S}

/-- Specialize the first object to the tensor unit. -/
def encode (d : NaturalData S) (X Z : C) : (X ⟶ S.obj (op Z)) ≃ (𝟙_ C ⟶ S.obj (op (X ⊗ Z))) where
  toFun f := d.curry (𝟙_ C) X Z ((λ_ X).hom ≫ f)
  invFun g := (λ_ X).inv ≫ (d.curry (𝟙_ C) X Z).symm g
  left_inv _ := by simp
  right_inv _ := by simp

private theorem encode_first (d : NaturalData S) {X X' Z : C} (g : X' ⟶ X) (f : X ⟶ S.obj (op Z)) :
    encode d X' Z (g ≫ f) = encode d X Z f ≫ S.map (g ▷ Z).op := by
  change d.curry _ _ _ _ = d.curry _ _ _ _ ≫ _
  rw [← d.middle, leftUnitor_naturality_assoc]

private theorem encode_last (d : NaturalData S) {X Z Z' : C} (g : Z' ⟶ Z) (f : X ⟶ S.obj (op Z)) :
    encode d X Z' (f ≫ S.map g.op) = encode d X Z f ≫ S.map (X ◁ g).op := by
  change d.curry _ _ _ _ = d.curry _ _ _ _ ≫ _
  rw [← d.last, Category.assoc]

private def rotate (d : NaturalData S) (X Y Z : C) :=
  ((encode d (X ⊗ Y) Z).trans (S.mapIso (α_ X Y Z).symm.op).homToEquiv).trans
    (encode d X (Y ⊗ Z)).symm

private theorem encode_rotate (d : NaturalData S) {X Y Z : C} (f : X ⊗ Y ⟶ S.obj (op Z)) :
    encode d X (Y ⊗ Z) (rotate d X Y Z f) = encode d (X ⊗ Y) Z f ≫ S.map (α_ X Y Z).inv.op :=
  (encode d X (Y ⊗ Z)).apply_symm_apply _

/-- A coherent choice constructed from any natural choice, using only its unit specialization. -/
def normalize (d : NaturalData S) : Data S where
  curry := rotate d
  first {X X' Y Z} g f := by
    apply (encode d X' (Y ⊗ Z)).injective
    rw [encode_rotate, encode_first, encode_first, encode_rotate]
    simp only [Category.assoc, ← S.map_comp, ← op_comp, associator_inv_naturality_left]
  middle {X Y Y' Z} g f := by
    apply (encode d X (Y' ⊗ Z)).injective
    rw [encode_rotate, encode_first, encode_last, encode_rotate]
    simp only [Category.assoc, ← S.map_comp, ← op_comp, associator_inv_naturality_middle]
  last {X Y Z Z'} g f := by
    apply (encode d X (Y ⊗ Z')).injective
    rw [encode_rotate, encode_last, encode_last, encode_rotate]
    simp only [Category.assoc, ← S.map_comp, ← op_comp, associator_inv_naturality_right]
  stages {X Y Z T} f := by
    apply (encode d X (Y ⊗ (Z ⊗ T))).injective
    rw [encode_rotate, encode_rotate, encode_last, encode_rotate, encode_first]
    simp only [Category.assoc, ← S.map_comp, ← op_comp]
    rw [pentagon_inv]

variable (d : Data S)

/-- Normalizing a coherent family recovers each of its original Hom-set bijections. -/
theorem normalize_coherent (X Y Z : C) (f : X ⊗ Y ⟶ S.obj (op Z)) :
    (normalize d.toNaturalData).curry X Y Z f = d.curry X Y Z f := by
  apply (encode d.toNaturalData X (Y ⊗ Z)).injective
  change encode _ _ _ (rotate _ _ _ _ _) = _
  rw [encode_rotate]
  change d.curry (𝟙_ C) (X ⊗ Y) Z ((λ_ (X ⊗ Y)).hom ≫ f) ≫ _ =
    d.curry (𝟙_ C) X (Y ⊗ Z) ((λ_ X).hom ≫ d.curry X Y Z f)
  rw [← d.first, d.stages, ← leftUnitor_tensor_hom_assoc]

private theorem tensor_domain {X Y Z : C} (f : X ⊗ Y ⟶ S.obj (op Z)) :
    d.curry (X ⊗ Y) (𝟙_ C) Z ((ρ_ (X ⊗ Y)).hom ≫ f) = f ≫ S.map (λ_ Z).hom.op := by
  apply (d.curry X Y ((𝟙_ C) ⊗ Z)).injective
  rw [d.stages, d.last, rightUnitor_tensor_hom, Category.assoc, Iso.inv_hom_id_assoc, d.middle]
  rw [Category.assoc, ← S.map_comp, ← op_comp, triangle_assoc_comp_right]

/-- Currying past the tensor unit is completely determined by the two unitors. -/
theorem unit_formula {X Z : C} (f : X ⟶ S.obj (op Z)) :
    d.curry X (𝟙_ C) Z ((ρ_ X).hom ≫ f) = f ≫ S.map (λ_ Z).hom.op := by
  apply (cancel_epi (λ_ X).hom).mp
  rw [← d.first, ← Category.assoc, rightUnitor_naturality, Category.assoc,
    tensor_domain, Category.assoc]

/-- In particular, the image of the right unitor is the dual of the left unitor. -/
theorem right_unitor (Z : C) :
    d.curry (S.obj (op Z)) (𝟙_ C) Z (ρ_ (S.obj (op Z))).hom = S.map (λ_ Z).hom.op := by
  simpa using unit_formula d (𝟙 (S.obj (op Z)))

omit [MonoidalCategory C] in
private theorem dual_arrow (T : C ⥤ Cᵒᵖ) (h₁ : T ⋙ S = 𝟭 C) (h₂ : S ⋙ T = 𝟭 Cᵒᵖ)
    (B P : C) (f : P ⟶ (T.obj B).unop) :
    (T.map (eqToHom (Functor.congr_obj h₁ B).symm ≫ S.map f.op)).unop =
      eqToHom (congrArg unop (Functor.congr_obj h₂ (op P))) ≫ f := by
  rw [T.map_comp, eqToHom_map, ← Functor.comp_map, Functor.congr_hom h₂]
  simp [unop_comp, eqToHom_unop]

private theorem dual_tensor_unit (U V E : C) (e : E = 𝟙_ C ⊗ U)
    (u : (𝟙_ C ⊗ U) ⊗ V = 𝟙_ C ⊗ (U ⊗ V)) (hu : (α_ (𝟙_ C) U V).hom = eqToHom u) :
    S.map (λ_ (U ⊗ V)).hom.op = S.map (((eqToHom e ≫ (λ_ U).hom) ▷ V)).op ≫
      eqToHom (congrArg (fun z => S.obj (op z)) ((congrArg (· ⊗ V) e).trans u)) := by
  subst E
  have hi : (α_ (𝟙_ C) U V).inv = eqToHom u.symm := by
    apply (cancel_epi (α_ (𝟙_ C) U V).hom).mp
    rw [Iso.hom_inv_id, hu]
    simp
  rw [leftUnitor_tensor_hom, hi, op_comp, S.map_comp, eqToHom_op, eqToHom_map]
  simp

/-- The identity asked in MO 424794, including both object transports from the strict inverses. -/
theorem par_unitor (T : C ⥤ Cᵒᵖ) (h₁ : T ⋙ S = 𝟭 C) (h₂ : S ⋙ T = 𝟭 Cᵒᵖ)
    (hα : ∀ X Y Z : C, ∃ e : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom e)
    (A B : C) :
    ∃ h : S.obj (op ((T.obj (S.obj (op (𝟙_ C ⊗ (T.obj B).unop)))).unop ⊗ (T.obj A).unop)) =
          S.obj (op (𝟙_ C ⊗ ((T.obj B).unop ⊗ (T.obj A).unop))),
      d.curry (S.obj (op ((T.obj B).unop ⊗ (T.obj A).unop))) (𝟙_ C)
          ((T.obj B).unop ⊗ (T.obj A).unop)
          (ρ_ (S.obj (op ((T.obj B).unop ⊗ (T.obj A).unop)))).hom =
        S.map (MonoidalCategoryStruct.tensorHom
          (T.map (d.curry B (𝟙_ C) (T.obj B).unop ((ρ_ B).hom ≫
            eqToHom (Functor.congr_obj h₁ B).symm))).unop (T.map (𝟙 A)).unop).op ≫ eqToHom h := by
  obtain ⟨u,hu⟩ := hα (𝟙_ C) (T.obj B).unop (T.obj A).unop
  let e := congrArg unop (Functor.congr_obj h₂ (op (𝟙_ C ⊗ (T.obj B).unop)))
  refine ⟨congrArg (fun z => S.obj (op z)) ((congrArg (· ⊗ (T.obj A).unop) e).trans u), ?_⟩
  rw [right_unitor, unit_formula, dual_arrow T h₁ h₂, T.map_id, unop_id, tensorHom_id]
  exact dual_tensor_unit _ _ _ e u hu

#print axioms normalize
#print axioms normalize_coherent
#print axioms unit_formula
#print axioms right_unitor
#print axioms par_unitor
end CoherentCurrying

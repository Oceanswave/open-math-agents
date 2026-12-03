import OMAStatements.S_mo_512584
import Mathlib.CategoryTheory.Category.Preorder

-- Credit: @Oceanswave
/-! We refute the equivalence between global and pointwise initial algebras for a bifunctor
`F : A × C ⥤ C`. Take `A` to be the walking arrow `zero ≤ one` and `C` to be the disjoint union
of an isolated object `star` and the poset `(ℕ, ≤)`. Define `F(zero, c) = c`, `F(one, star) = star`,
and `F(one, nat n) = nat (n + 1)`. Every global `F̂`-algebra `N` satisfies `F(one, N(one)) ≤ N(one)`,
forcing `N(one) = star` (since `n + 1 ≤ n` is impossible) and hence `N(zero) = star` (since
`N(zero) ≤ N(one)`). Thus the constant `star` algebra `M` is globally initial. However, at `zero`
the pointwise endofunctor is the identity on `C`, and `(nat 0, id)` is a pointwise algebra receiving
no morphism from `star`, so `pointwiseAlgebra F M zero` is not initial. -/

namespace OMA.RefutB44_mo_512584

open CategoryTheory

private inductive ObjA : Type
  | zero
  | one

private def leA : ObjA → ObjA → Prop
  | .zero, _ => True
  | .one, .zero => False
  | .one, .one => True

private instance : Preorder ObjA where
  le := leA
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [leA] at hab hbc ⊢

private inductive ObjC : Type
  | star
  | nat (n : ℕ)

private def leC : ObjC → ObjC → Prop
  | .star, .star => True
  | .nat m, .nat n => m ≤ n
  | _, _ => False

private instance : Preorder ObjC where
  le := leC
  le_refl c := by
    cases c with
    | star => trivial
    | nat n => exact Nat.le_refl n
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [leC] at hab hbc ⊢
    exact Nat.le_trans hab hbc

private def fObj : ObjA × ObjC → ObjC
  | (.zero, c) => c
  | (.one, .star) => .star
  | (.one, .nat n) => .nat (n + 1)

private lemma fObj_mono : ∀ {p q : ObjA × ObjC}, p.1 ≤ q.1 → p.2 ≤ q.2 → fObj p ≤ fObj q
  | (.zero, .star), (.zero, .star), _, _ => trivial
  | (.zero, .nat _), (.zero, .nat _), _, h2 => h2
  | (.zero, .star), (.one, .star), _, _ => trivial
  | (.zero, .nat _), (.one, .nat _), _, h2 => Nat.le_trans h2 (Nat.le_succ _)
  | (.one, .star), (.one, .star), _, _ => trivial
  | (.one, .nat _), (.one, .nat _), _, h2 => Nat.succ_le_succ h2
  | (.zero, .star), (.zero, .nat _), _, h2 => False.elim h2
  | (.zero, .nat _), (.zero, .star), _, h2 => False.elim h2
  | (.zero, .star), (.one, .nat _), _, h2 => False.elim h2
  | (.zero, .nat _), (.one, .star), _, h2 => False.elim h2
  | (.one, _), (.zero, _), h1, _ => False.elim h1
  | (.one, .star), (.one, .nat _), _, h2 => False.elim h2
  | (.one, .nat _), (.one, .star), _, h2 => False.elim h2

private def F : ObjA × ObjC ⥤ ObjC where
  obj := fObj
  map f := homOfLE (fObj_mono (leOfHom f.1) (leOfHom f.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def constStar : ObjA ⥤ ObjC where
  obj _ := ObjC.star
  map _ := 𝟙 ObjC.star
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

private def M : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F) where
  a := constStar
  str :=
    { app := fun a => homOfLE (by change fObj (a, ObjC.star) ≤ ObjC.star; cases a <;> trivial)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

private lemma obj_one_eq_star (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)) :
    N.a.obj .one = .star := by
  have hle : fObj (.one, N.a.obj .one) ≤ N.a.obj .one := leOfHom (N.str.app .one)
  cases h : N.a.obj .one with
  | star => rfl
  | nat n =>
    rw [h] at hle
    exact absurd hle (Nat.not_succ_le_self n)

private lemma obj_eq_star (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F))
    (a : ObjA) : N.a.obj a = .star := by
  cases a with
  | one => exact obj_one_eq_star N
  | zero =>
    have hle : N.a.obj .zero ≤ N.a.obj .one :=
      leOfHom (N.a.map (homOfLE (show ObjA.zero ≤ ObjA.one from trivial)))
    rw [obj_one_eq_star N] at hle
    cases h : N.a.obj .zero with
    | star => rfl
    | nat _ =>
      rw [h] at hle
      exact False.elim hle

private def isInitialM : Limits.IsInitial M :=
  Limits.IsInitial.ofUniqueHom
    (fun N =>
      { f :=
          { app := fun a => homOfLE (by change ObjC.star ≤ N.a.obj a; rw [obj_eq_star N a])
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by
          ext _
          exact Subsingleton.elim _ _ })
    (fun _ _ => by
      apply Endofunctor.Algebra.ext
      ext _
      exact Subsingleton.elim _ _)

private lemma not_isInitial_pointwise_zero :
    ¬ Nonempty (Limits.IsInitial (OMA.S_mo_512584.pointwiseAlgebra F M .zero)) := by
  rintro ⟨hinit⟩
  let N0 : Endofunctor.Algebra (OMA.S_mo_512584.pointwiseEndofunctor F .zero) :=
    { a := ObjC.nat 0
      str := 𝟙 (ObjC.nat 0) }
  have hle : ObjC.star ≤ ObjC.nat 0 := leOfHom (hinit.to N0).f
  exact False.elim hle

private lemma refutation :
    ¬ (∀ (A C : Type) [SmallCategory A] [SmallCategory C]
        (F : A × C ⥤ C)
        (M : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)),
        Nonempty (Limits.IsInitial M) ↔
          ∀ a : A, Nonempty (Limits.IsInitial (OMA.S_mo_512584.pointwiseAlgebra F M a))) := by
  intro h
  exact not_isInitial_pointwise_zero (((h ObjA ObjC F M).mp ⟨isInitialM⟩) .zero)

end OMA.RefutB44_mo_512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) :=
  OMA.RefutB44_mo_512584.refutation

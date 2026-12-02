import OMAStatements.S_mo_138682
import Mathlib

-- Credit: @Oceanswave

open Set

namespace OMA.P_mo_138682

open OMA.S_mo_138682

private lemma subset_hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) : A ⊆ hull f A := by
  intro p hp
  rw [hull, mem_sInter]
  rintro S ⟨hAS, _⟩
  exact hAS hp

private lemma hull_minimal {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) {A S : Set (Sigma X)}
    (hS : Compatible f S) (hAS : A ⊆ S) : hull f A ⊆ S := by
  intro p hp
  rw [hull, mem_sInter] at hp
  exact hp S ⟨hAS, hS⟩

private lemma compatible_hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) : Compatible f (hull f A) := by
  constructor
  · intro i u
    simp only [hull, mem_sInter]
    constructor
    · intro h x hx S hS
      exact (hS.2.1 i u).mp (h S hS) x hx
    · intro h S hS
      exact (hS.2.1 i u).mpr fun x hx => h x hx S hS
  · intro i j hij x
    simp only [hull, mem_sInter]
    constructor
    · intro h S hS
      exact (hS.2.2 i j hij x).mp (h S hS)
    · intro h S hS
      exact (hS.2.2 i j hij x).mpr (h S hS)

private def J {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (S : Set (ClosedSets f)) : ClosedSets f :=
  ⟨hull f (⋃₀ (Subtype.val '' S)), compatible_hull f _⟩

private def e {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (i : I) (x : X i) : ClosedSets f :=
  ⟨hull f {⟨i, x⟩}, compatible_hull f _⟩

private lemma J_subset_iff {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (ClosedSets f)) (S : ClosedSets f) :
    (J f A).val ⊆ S.val ↔ ∀ T : ClosedSets f, T ∈ A → T.val ⊆ S.val := by
  constructor
  · intro hsub T hT
    exact Subset.trans (Subset.trans (subset_sUnion_of_mem (mem_image_of_mem Subtype.val hT)) (subset_hull f _)) hsub
  · intro h
    refine hull_minimal f S.2 (sUnion_subset ?_)
    rintro _ ⟨T, hT, rfl⟩
    exact h T hT

private lemma compatible_down {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) {Y : Type} [CompleteLattice Y]
    (g : ∀ i, sSupHom (X i) Y) (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (y : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ y} := by
  constructor
  · intro i u
    change g i (sSup u) ≤ y ↔ ∀ x ∈ u, g i x ≤ y
    rw [map_sSup, sSup_le_iff]
    constructor
    · intro h x hx
      exact h (g i x) ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      exact h x hx
  · intro i j hij x
    change g j (f i j hij x) ≤ y ↔ g i x ≤ y
    rw [hg i j hij x]

end OMA.P_mo_138682

open Set OMA.P_mo_138682 OMA.S_mo_138682 in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  refine ⟨J f, e f, fun _ => rfl, J_subset_iff f, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i u
    apply Subtype.ext
    apply Subset.antisymm
    · refine hull_minimal f (J f (e f i '' u)).2 ?_
      rw [singleton_subset_iff]
      refine ((J f (e f i '' u)).2.1 i u).mpr fun x hx => ?_
      have hmem : (⟨i, x⟩ : Sigma X) ∈ (e f i x).val :=
        subset_hull f {⟨i, x⟩} (mem_singleton _)
      exact subset_hull f _ (mem_sUnion.mpr ⟨(e f i x).val, ⟨e f i x, ⟨x, hx, rfl⟩, rfl⟩, hmem⟩)
    · rw [J_subset_iff f]
      rintro _ ⟨x, hx, rfl⟩
      refine hull_minimal f (e f i (sSup u)).2 ?_
      rw [singleton_subset_iff]
      have hsup : (⟨i, sSup u⟩ : Sigma X) ∈ (e f i (sSup u)).val :=
        subset_hull f {⟨i, sSup u⟩} (mem_singleton _)
      exact ((e f i (sSup u)).2.1 i u).mp hsup x hx
  · intro i j hij x
    apply Subtype.ext
    apply Subset.antisymm
    · refine hull_minimal f (e f i x).2 ?_
      rw [singleton_subset_iff]
      exact ((e f i x).2.2 i j hij x).mpr (subset_hull f {⟨i, x⟩} (mem_singleton _))
    · refine hull_minimal f (e f j (f i j hij x)).2 ?_
      rw [singleton_subset_iff]
      exact ((e f j (f i j hij x)).2.2 i j hij x).mp
        (subset_hull f {⟨j, f i j hij x⟩} (mem_singleton _))
  · intro Y _ g hg
    let G : ClosedSets f → Y := fun S => sSup {y : Y | ∃ p ∈ S.val, y = g p.1 p.2}
    refine ⟨G, ⟨?_, ?_⟩, ?_⟩
    · intro S
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hsub : (J f S).val ⊆ {q : Sigma X | g q.1 q.2 ≤ sSup (G '' S)} := by
          refine hull_minimal f (compatible_down f g hg (sSup (G '' S))) (sUnion_subset ?_)
          rintro _ ⟨T, hT, rfl⟩ q hq
          exact le_trans
            (le_sSup (s := {y : Y | ∃ p ∈ T.val, y = g p.1 p.2}) ⟨q, hq, rfl⟩)
            (le_sSup (mem_image_of_mem G hT))
        exact hsub hp
      · refine sSup_le ?_
        rintro _ ⟨T, hT, rfl⟩
        refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hTsub : T.val ⊆ (J f S).val :=
          (J_subset_iff f S (J f S)).mp Subset.rfl T hT
        exact le_sSup ⟨p, hTsub hp, rfl⟩
    · intro i x
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hsub : (e f i x).val ⊆ {q : Sigma X | g q.1 q.2 ≤ g i x} := by
          refine hull_minimal f (compatible_down f g hg (g i x)) ?_
          rw [singleton_subset_iff]
          exact le_rfl
        exact hsub hp
      · exact le_sSup ⟨⟨i, x⟩, subset_hull f {⟨i, x⟩} (mem_singleton _), rfl⟩
    · rintro G' ⟨hG'J, hG'e⟩
      funext S
      let A : Set (ClosedSets f) := {T | ∃ p ∈ S.val, T = e f p.1 p.2}
      have hSA : S = J f A := by
        apply Subtype.ext
        apply Subset.antisymm
        · intro p hp
          rcases p with ⟨i, x⟩
          have hp_in : (⟨i, x⟩ : Sigma X) ∈ (e f i x).val :=
            subset_hull f {⟨i, x⟩} (mem_singleton _)
          exact subset_hull f _
            (mem_sUnion.mpr ⟨(e f i x).val, ⟨e f i x, ⟨⟨i, x⟩, hp, rfl⟩, rfl⟩, hp_in⟩)
        · rw [J_subset_iff f]
          rintro _ ⟨⟨i, x⟩, hp, rfl⟩
          refine hull_minimal f S.2 ?_
          rw [singleton_subset_iff]
          exact hp
      have himg : G' '' A = {y : Y | ∃ p ∈ S.val, y = g p.1 p.2} := by
        ext y
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, hG'e p.1 p.2⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨e f p.1 p.2, ⟨p, hp, rfl⟩, hG'e p.1 p.2⟩
      conv_lhs => rw [hSA, hG'J, himg]

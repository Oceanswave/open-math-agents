import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2
import Mathlib

-- Credit: @Oceanswave

/-!
Uniform hypergeometric vertex-subsampling for monochromatic `k`-cliques: double-counting
incidences `S ⊆ T` (`|S| = k`, `|T| = m`) shows the average count over `m`-subsets of `Fin M`
is at most `B`, yielding an induced subgraph on `Fin m` with at most `B` monochromatic `k`-cliques.
-/

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  intro M m k B H hkm hmM hbound
  let F : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter fun S : Finset (Fin M) =>
      H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M))
  let A : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard m
  have hAcard : A.card = M.choose m := by
    dsimp only [A]; rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hcount : ∀ S ∈ F, (A.filter (S ⊆ ·)).card = (M - k).choose (m - k) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hcard : (univ \ S).card = M - k := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hSk]
    rw [← hcard, ← card_powersetCard]
    refine card_bij (fun T _ => T \ S) (fun T hT => ?_) (fun T₁ hT₁ T₂ hT₂ heq => ?_) (fun U hU => ?_)
    · obtain ⟨hTA, hST⟩ := mem_filter.mp hT
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ T) Finset.Subset.rfl,
        by rw [card_sdiff_of_subset hST, (mem_powersetCard.mp hTA).2, hSk]⟩
    · rw [← sdiff_union_of_subset (mem_filter.mp hT₁).2, ← sdiff_union_of_subset (mem_filter.mp hT₂).2, heq]
    · obtain ⟨hUs, hUc⟩ := mem_powersetCard.mp hU
      have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun x hx => (mem_sdiff.mp (hUs hx)).2
      exact ⟨U ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_union_of_disjoint hdisj, hUc, hSk]; omega⟩, Finset.subset_union_right⟩,
        union_sdiff_cancel_right hdisj⟩
  have hsum : ∑ T ∈ A, (F.filter (· ⊆ T)).card = F.card * (M - k).choose (m - k) := by
    calc ∑ T ∈ A, (F.filter (· ⊆ T)).card
        = ∑ T ∈ A, ∑ S ∈ F, if S ⊆ T then 1 else 0 := by simp_rw [card_filter]
      _ = ∑ S ∈ F, ∑ T ∈ A, if S ⊆ T then 1 else 0 := sum_comm
      _ = ∑ S ∈ F, (A.filter (S ⊆ ·)).card := by simp_rw [card_filter]
      _ = F.card * (M - k).choose (m - k) := sum_const_nat hcount
  have havg : ∑ T ∈ A, (F.filter (· ⊆ T)).card ≤ ∑ _ ∈ A, B := by
    rw [hsum, sum_const, Nat.nsmul_eq_mul, hAcard]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hkm)
    calc m.choose k * (F.card * (M - k).choose (m - k))
        = (m.choose k * F.card) * (M - k).choose (m - k) := by ring
      _ ≤ (B * M.choose k) * (M - k).choose (m - k) := Nat.mul_le_mul_right _ hbound
      _ = B * (M.choose k * (M - k).choose (m - k)) := by ring
      _ = m.choose k * (M.choose m * B) := by rw [← Nat.choose_mul (n := M) hkm]; ring
  obtain ⟨T, hTA, hTB⟩ := exists_le_of_sum_le
    (card_pos.mp (by rw [hAcard]; exact Nat.choose_pos hmM)) havg
  let eqv : T ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (mem_powersetCard.mp hTA).2)
  let e : Fin m ↪ Fin M := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨H.comap e, (card_le_card_of_injOn (Finset.map e) ?_ (Finset.map_injective e).injOn).trans hTB⟩
  intro S hS
  obtain ⟨hSk, hcl⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_map, (mem_powersetCard.mp hSk).2]⟩, ?_⟩, ?_⟩
  · rcases hcl with hcl | hcl
    · left; intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      exact hcl (mem_coe.mpr ha) (mem_coe.mpr hb) fun h => hxy (congrArg e h)
    · right; intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      exact ⟨hxy, (hcl (mem_coe.mpr ha) (mem_coe.mpr hb) fun h => hxy (congrArg e h)).2⟩
  · intro x hx; obtain ⟨a, _, rfl⟩ := mem_map.mp hx; exact (eqv.symm a).property

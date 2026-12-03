import OMAStatements.S_arxiv_2601_04872
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2601.04872`: Value-group index for a composite valuation

Consider the group homomorphism `f : J →* Γ ⧸ H` obtained by restricting the quotient map
`QuotientGroup.mk' H : Γ →* Γ ⧸ H` to `J`.

- `f` is surjective: for any `g : Γ`, surjectivity of `H → Γ ⧸ J` gives `h ∈ H` with
  `(h.val : Γ ⧸ J) = (g : Γ ⧸ J)`, so `h.val⁻¹ * g ∈ J` and
  `f ⟨h.val⁻¹ * g, _⟩ = (h.val⁻¹ * g : Γ ⧸ H) = (g : Γ ⧸ H)`.
- The kernel `(⊥ : Subgroup (Γ ⧸ H)).comap f` is `(H ⊓ J).subgroupOf J`.

By `Subgroup.index_comap_of_surjective`, the index of `(H ⊓ J).subgroupOf J` in `J`—which is
`(H ⊓ J).relIndex J`—equals `(⊥ : Subgroup (Γ ⧸ H)).index = Nat.card (Γ ⧸ H) = H.index`.
-/

namespace OMA.S_arxiv_2601_04872.ProofAux

private lemma main_proof : ∀ (Γ : Type) [CommGroup Γ] (H J : Subgroup Γ),
    Function.Surjective (fun h : H => (h.val : Γ ⧸ J)) →
    H.index = (H ⊓ J).relIndex J := by
  intro Γ _ H J hsurj
  let f : J →* Γ ⧸ H := (QuotientGroup.mk' H).comp J.subtype
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    obtain ⟨h, hh⟩ := hsurj (g : Γ ⧸ J)
    have hmemJ : h.val⁻¹ * g ∈ J := QuotientGroup.eq.1 hh
    refine ⟨⟨h.val⁻¹ * g, hmemJ⟩, ?_⟩
    change QuotientGroup.mk' H (h.val⁻¹ * g) = QuotientGroup.mk' H g
    rw [map_mul, QuotientGroup.mk'_apply H h.val⁻¹,
      (QuotientGroup.eq_one_iff h.val⁻¹).2 (H.inv_mem h.property), one_mul]
  have hcomap : (⊥ : Subgroup (Γ ⧸ H)).comap f = (H ⊓ J).subgroupOf J := by
    ext j
    rw [Subgroup.mem_comap, Subgroup.mem_bot, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    change (j.val : Γ ⧸ H) = 1 ↔ j.val ∈ H ∧ j.val ∈ J
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hj => ⟨hj, j.property⟩, fun hj => hj.1⟩
  calc H.index
      = Nat.card (Γ ⧸ H) := H.index_eq_card
    _ = (⊥ : Subgroup (Γ ⧸ H)).index := Subgroup.index_bot.symm
    _ = ((⊥ : Subgroup (Γ ⧸ H)).comap f).index :=
        (Subgroup.index_comap_of_surjective (⊥ : Subgroup (Γ ⧸ H)) hf_surj).symm
    _ = ((H ⊓ J).subgroupOf J).index := by rw [hcomap]
    _ = (H ⊓ J).relIndex J := rfl

end OMA.S_arxiv_2601_04872.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main :=
  OMA.S_arxiv_2601_04872.ProofAux.main_proof

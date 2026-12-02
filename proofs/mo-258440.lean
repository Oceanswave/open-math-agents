import OMAStatements.S_mo_258440
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hB hT
  have h1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t,
      ∑ B ∈ 𝓑, (if T ⊆ B then (1 : ℕ) else 0) = l * (Fintype.card V).choose t := by
    have hinner : ∀ T ∈ (Finset.univ : Finset V).powersetCard t,
        ∑ B ∈ 𝓑, (if T ⊆ B then (1 : ℕ) else 0) = l := by
      intro T hTmem
      rw [← Finset.card_filter]
      exact hT T (Finset.mem_powersetCard.mp hTmem).2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, mul_comm]
  have h2 : ∑ B ∈ 𝓑, ∑ T ∈ (Finset.univ : Finset V).powersetCard t,
      (if T ⊆ B then (1 : ℕ) else 0) = 𝓑.card * k.choose t := by
    have hinner : ∀ B ∈ 𝓑, ∑ T ∈ (Finset.univ : Finset V).powersetCard t,
        (if T ⊆ B then (1 : ℕ) else 0) = k.choose t := by
      intro B hBmem
      rw [← Finset.card_filter]
      have hfilt : ((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B) =
          B.powersetCard t := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [hfilt, Finset.card_powersetCard, hB B hBmem]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [← h1, Finset.sum_comm, h2]

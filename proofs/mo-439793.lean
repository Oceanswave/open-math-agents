import OMAStatements.S_mo_439793
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-439793`

No `2 × 4` binary matrix over `ZMod 2` can have every pair of distinct columns linearly
independent: pairwise linear independence forces all four columns to be nonzero and distinct,
contradicting `|((Fin 2 → ZMod 2) \ {0})| = 3 < 4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    have hex : ∃ j : Fin 4, i ≠ j := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hij⟩ := hex
    exact LinearIndependent.ne_zero (0 : Fin 2) (hA i j hij)
  have hinj : Function.Injective A.col := by
    intro i j heq
    by_contra hij
    have h01 : (0 : Fin 2) = 1 :=
      (hA i j hij).injective (show (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) 0 =
        ![A.col i, A.col j] 1 from heq)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have hsub : Finset.image A.col Finset.univ ⊆
      (Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hne i, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 2 → ZMod 2))] at hcard
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  norm_num at hcard

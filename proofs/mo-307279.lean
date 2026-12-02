import OMAStatements.S_mo_307279
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro _ _ _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩

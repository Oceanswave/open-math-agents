import OMAStatements.S_mo_173146
import Mathlib

-- Credit: @Oceanswave

/-!
A continuous bijection from a compact topological space to a Hausdorff space is a homeomorphism,
proved directly from `isHomeomorph_iff_continuous_bijective`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173146.main := by
  intro _ _ _ _ _ _ _ hf hbij
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hbij⟩

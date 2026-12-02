import OMAStatements.S_mo_421132
import Mathlib

-- Credit: @Oceanswave

/-!
Hahn-Banach norm-preserving extension theorem for real normed spaces: every continuous linear
functional on a subspace `p` of a real normed space `E` extends to `E` with the same operator norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro _ _ _ p f
  exact exists_extension_norm_eq p f

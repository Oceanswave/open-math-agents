import OMAStatements.S_mo_145062
import Mathlib

-- Credit: @Oceanswave

/-!
# Vandermonde determinant

Proves `det(vandermonde v) = ∏_{i < j} (v j - v i)` for any `v : Fin n → ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145062.main := by
  intro _ v
  exact Matrix.det_vandermonde v

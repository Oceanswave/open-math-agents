import OMAStatements.S_mo_140252
import Mathlib

-- Credit: @Oceanswave

/-!
Finite-dimensional spectral theorem for Hermitian matrices over `ℝ` or `ℂ`:
every Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜` has real eigenvalues
`hA.eigenvalues : Fin n → ℝ` such that its characteristic polynomial factors as
`A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (hA.eigenvalues i : 𝕜))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140252.main := by
  intro _ _ _ _ hA
  exact ⟨hA.eigenvalues, hA.charpoly_eq⟩

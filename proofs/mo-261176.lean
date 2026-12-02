import OMAStatements.S_mo_261176
import Mathlib

-- Credit: @Oceanswave

/-!
Monotone convergence theorem (Beppo Levi lemma) for the Lebesgue integral on `ℝ`:
for a pointwise monotone sequence of measurable functions `f : ℕ → ℝ → ENNReal`,
`∫⁻ x, ⨆ n, f n x = ⨆ n, ∫⁻ x, f n x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro _ hf hmono
  exact MeasureTheory.lintegral_iSup hf hmono

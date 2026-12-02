import OMAStatements.S_mo_315624
import Mathlib

-- Credit: @Oceanswave

/-!
Radon-Nikodym theorem on `ℝ`: if `μ` is a finite measure and `ν` is a `σ`-finite
measure with `μ ≪ ν`, then `μ` and `ν` admit a Lebesgue decomposition and
`ν.withDensity (μ.rnDeriv ν) = μ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315624.main := by
  intro μ ν _ _ h
  exact MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν h

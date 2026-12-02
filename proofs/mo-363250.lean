import OMAStatements.S_mo_363250
import Mathlib

-- Credit: @Oceanswave

/-!
Minkowski's convex body theorem: if `F` is a fundamental domain of a countable
subgroup `L` in a finite-dimensional real normed space `E` equipped with an
additive Haar measure `μ`, and `s` is a symmetric convex set with
`μ F * 2 ^ Module.finrank ℝ E < μ s`, then `s` contains a nonzero element of `L`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363250.main := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ fund hsymm hconv hvol
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund hsymm hconv hvol

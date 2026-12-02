import OMAStatements.S_mo_25052
import Mathlib

-- Credit: @Oceanswave

/-!
Carathéodory's convexity theorem in `ℝⁿ`: the convex hull of any set `s` equals the union of the
convex hulls of the affinely independent finite subsets of `s`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_25052.main :=
  fun _ _ => convexHull_eq_union

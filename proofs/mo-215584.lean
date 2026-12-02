import OMAStatements.S_mo_215584
import Mathlib

-- Credit: @Oceanswave

/-!
# Krein–Milman theorem in Euclidean space

Every compact convex subset `K` of `EuclideanSpace ℝ (Fin n)` equals the closure of the
convex hull of its extreme points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro _ _ hK hconv
  exact closure_convexHull_extremePoints hK hconv

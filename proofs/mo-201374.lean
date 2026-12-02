import OMAStatements.S_mo_201374

/-!
# Thales' theorem in the Euclidean plane

Credit: @Oceanswave

If `[a, c]` is a diameter of a circle `s` in `EuclideanSpace ℝ (Fin 2)`, then `∠ a b c = π / 2` if
and only if `b ∈ s` (`EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_201374.main :=
  fun _ _ _ _ hd => EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter hd

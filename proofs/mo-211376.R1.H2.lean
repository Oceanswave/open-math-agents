import OMAReductions.R_mo_211376_R1
import Mathlib

open OMA.S_mo_211376 OMA.R_mo_211376_R1 Affine NormedSpace
open scoped RealInnerProductSpace


private theorem determined_by_edges {n : ℕ} (s : Simplex ℝ (Space n) n) (i : Fin (n+1))
    {a b : Space n} (h : ∀ k, inner ℝ a (s.points k - s.points i) =
      inner ℝ b (s.points k - s.points i)) : a = b := by
  let z := a - b
  have hx : z + s.points i ∈ affineSpan ℝ (Set.range s.points) := by
    rw [s.span_eq_top (by simp [Space])]
    trivial
  obtain ⟨w, hw, he⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  have rep : ∑ k, w k • (s.points k - s.points i) = z := by
    calc
      _ = Finset.univ.affineCombination ℝ s.points w -ᵥ s.points i :=
        Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w s.points (s.points i) hw
      _ = z := by rw [← he]; simp [vsub_eq_sub]
  have ortho (k) : inner ℝ z (s.points k - s.points i) = 0 := by simp [z, inner_sub_left, h k]
  have hz : inner ℝ z z = 0 := by
    conv_lhs => rhs; rw [← rep]
    simp [inner_sum, real_inner_smul_right, ortho]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem OMA.solution : OMA.R_mo_211376_R1.H2 := by
  intro n _ s reg hc
  classical
  obtain ⟨L, edges⟩ := reg
  let p := s.points
  let u (i : Fin (n+1)) : Space n := -normalize (p i -ᵥ EuclideanGeometry.orthogonalProjection
    (affineSpan ℝ (s.points '' {i}ᶜ)) (p i))
  have height (i) : s.signedInfDist i (p i) = s.height i := by
    simpa only [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub] using
      s.signedInfDist_apply_self i
  have unit (i) : ‖u i‖ = 1 := by
    dsimp only [u]
    rw [norm_neg, norm_normalize_eq_one_iff]
    intro hz
    have he := height i
    simp only [p, Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
      show s.points i -ᵥ ↑(EuclideanGeometry.orthogonalProjection
        (affineSpan ℝ (s.points '' {i}ᶜ)) (s.points i)) = 0 from hz,
      NormedSpace.normalize_zero_eq_zero, inner_zero_left] at he
    linarith [s.height_pos i]
  have offset (i) (x : Space n) : s.signedInfDist i x = s.inradius - inner ℝ (u i) x := by
    have hh := s.signedInfDist_incenter i
    rw [hc] at hh
    have diff : s.signedInfDist i x - s.signedInfDist i 0 = -inner ℝ (u i) x := by
      simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
        vsub_eq_sub, u, p, inner_neg_left, neg_neg, inner_sub_right, inner_zero_right]
      ring
    linarith
  have face (i j) : inner ℝ (u i) (p j - p i) = if j = i then 0 else s.height i := by
    split_ifs with h
    · simp [h]
    · have hz := s.signedInfDist_apply_of_ne h
      rw [inner_sub_right]
      linarith [offset i (p i), offset i (p j), height i, show s.signedInfDist i (p j) = 0 from hz]
  refine ⟨u, unit, ?_, ?_⟩
  · let v (i : Fin (n+1)) := ∑ j, (p j - p i)
    let C := ((n:ℝ)+1)*L^2/2
    have gram (i j k : Fin (n+1)) (ki : k ≠ i) :
        inner ℝ (p j - p i) (p k - p i) =
          (if j = i then 0 else L^2/2) + (if j = k then L^2/2 else 0) := by
      by_cases ji : j = i
      · subst j
        simp [ki.symm]
      by_cases jk : j = k
      · subst j
        simp [ki, ← dist_eq_norm, p, edges k i ki]
      rw [if_neg ji, if_neg jk, add_zero,
        real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
      simp [sub_sub_sub_cancel_right, ← dist_eq_norm, p, edges j i ji, edges k i ki, edges j k jk]
      ring
    have dotv (i k : Fin (n+1)) (ki : k ≠ i) : inner ℝ (v i) (p k - p i) = C := by
      simp only [v, sum_inner, gram i _ k ki, Finset.sum_add_distrib]
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem, C]
      ring
    have scale (i) : v i = (C / s.height i) • u i := by
      apply determined_by_edges s i
      intro k
      by_cases ki : k = i
      · simp [ki]
      change inner ℝ (v i) (p k - p i) = _
      rw [dotv i k ki, real_inner_smul_left, face, if_neg ki]
      field_simp [(s.height_pos i).ne']
    have self (i) : inner ℝ (u i) (v i) = (n:ℝ)*s.height i := by
      simp only [v, inner_sum]
      simp only [face]
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
    have cross (i j : Fin (n+1)) (ij : i ≠ j) : inner ℝ (u i) (v j) = -s.height i := by
      calc
        _ = ∑ k, (inner ℝ (u i) (p k - p i) - inner ℝ (u i) (p j - p i)) := by
          simp only [v, inner_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [← inner_sub_right, sub_sub_sub_cancel_right]
        _ = _ := by
          simp only [face, if_neg ij.symm, Finset.sum_sub_distrib]
          simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
          ring
    have hcst (i) : C = ((n:ℝ)*s.height i)*s.height i := by
      have h := self i
      rw [scale, real_inner_smul_right, real_inner_self_eq_norm_sq, unit, one_pow, mul_one] at h
      exact (div_eq_iff (s.height_pos i).ne').mp h
    intro i j hij
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have he : s.height i = s.height j := by
      have e : s.height i ^ 2 = s.height j ^ 2 := by
        apply mul_left_cancel₀ (ne_of_gt hn)
        nlinarith only [hcst i, hcst j]
      simpa only [abs_of_pos (s.height_pos i), abs_of_pos (s.height_pos j)] using
        (sq_eq_sq_iff_abs_eq_abs _ _).mp e
    have h := cross i j hij
    rw [scale, real_inner_smul_right, hcst j, mul_div_cancel_right₀ _ (s.height_pos j).ne', he] at h
    have cancel : (inner ℝ (u i) (u j) * (n : ℝ)) * s.height j = (-1) * s.height j := by
      linarith only [h]
    rw [← neg_div, eq_div_iff (ne_of_gt hn)]
    exact mul_right_cancel₀ (s.height_pos j).ne' cancel
  · ext x
    rw [closed_iff]
    change (¬ ∃ i, s.inradius < inner ℝ (u i) x) ↔ _
    simp [offset]


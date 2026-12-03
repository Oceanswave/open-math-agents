import OMAReductions.R_mo_211376_R1
import Mathlib

open OMA.S_mo_211376 Affine NormedSpace Submodule Metric Set
open scoped RealInnerProductSpace



private theorem proper_transitive {d : ℕ} (hd : 2 ≤ d) (x y : Space d) (h : ‖x‖ = ‖y‖) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, LinearMap.det U.toLinearMap = 1 ∧ U x = y := by
  by_cases eq : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp, eq⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero, norm_eq_zero] at h
    exact eq h
  have dim := (ℝ ∙ y).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hy] at dim
  have dd : Module.finrank ℝ (Space d) = d := by simp [Space]
  have pos : 0 < Module.finrank ℝ (ℝ ∙ y)ᗮ := by omega
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp pos
  have hw' : (w : Space d) ≠ 0 := Subtype.coe_ne_coe.mpr hw
  have yw : y ∈ (ℝ ∙ (w : Space d))ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left]
    exact mem_orthogonal_singleton_iff_inner_right.mp w.property
  let A := (ℝ ∙ (x - y))ᗮ.reflection
  let B := (ℝ ∙ (w : Space d))ᗮ.reflection
  refine ⟨A.trans B, ?_, ?_⟩
  · change LinearMap.det (B.toLinearMap.comp A.toLinearMap) = 1
    rw [LinearMap.det_comp]
    have detH (u : Space d) (hu : u ≠ 0) :
        LinearMap.det (ℝ ∙ u)ᗮ.reflection.toLinearMap = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hu, pow_one]
    rw [show LinearMap.det B.toLinearMap = -1 from detH _ hw',
      show LinearMap.det A.toLinearMap = -1 from detH _ (sub_ne_zero.mpr eq)]
    norm_num
  · change B (A x) = y
    rw [show A x = y from reflection_sub h]
    exact reflection_mem_subspace_eq_self yw

/-- A convex set containing the origin in its interior and a point outside the
radius-R ball covers that ball by finitely many proper rotations of itself. -/
private theorem proper_cover {d : ℕ} (hd : 2 ≤ d) {T : Set (Space d)} (conv : Convex ℝ T)
    (zero : (0 : Space d) ∈ interior T) {q : Space d} (hq : q ∈ T)
    {R : ℝ} (far : R < ‖q‖) :
    ∃ (k : ℕ) (U : Fin k → (Space d ≃ₗᵢ[ℝ] Space d)),
      (∀ j, LinearMap.det (U j).toLinearMap = 1) ∧ closedBall 0 R ⊆ ⋃ j, U j ⁻¹' T := by
  classical
  let G := {U : Space d ≃ₗᵢ[ℝ] Space d // LinearMap.det U.toLinearMap = 1}
  let V (g : G) := g.val ⁻¹' interior T
  have cover : closedBall 0 R ⊆ ⋃ g, V g := by
    intro x hx
    have small : ‖x‖ < ‖q‖ := lt_of_le_of_lt (by simpa using hx : ‖x‖ ≤ R) far
    by_cases hx0 : x = 0
    · exact mem_iUnion.mpr ⟨⟨LinearIsometryEquiv.refl ℝ _, by simp⟩, hx0 ▸ zero⟩
    let a := ‖x‖ / ‖q‖
    have px := norm_pos_iff.mpr hx0
    have pq := px.trans small
    have pa : 0 < a := div_pos px pq
    have la : a < 1 := (div_lt_one pq).mpr small
    have seg : a • q ∈ openSegment ℝ (0 : Space d) q :=
      ⟨1-a, a, sub_pos.mpr la, pa, by ring, by simp⟩
    have ne : ‖x‖ = ‖a • q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos pa, div_mul_cancel₀ _ pq.ne']
    obtain ⟨U, det, he⟩ := proper_transitive hd x _ ne
    refine mem_iUnion.mpr ⟨⟨U,det⟩, ?_⟩
    change U x ∈ interior T
    exact he ▸ conv.openSegment_interior_self_subset_interior zero hq seg
  obtain ⟨f, sub⟩ := (isCompact_closedBall (0 : Space d) R).elim_finite_subcover V
    (fun g ↦ isOpen_interior.preimage g.val.continuous) cover
  let e := (Fintype.equivFin f).symm
  refine ⟨Fintype.card f, fun j ↦ (e j).val.val, fun j ↦ (e j).val.property, ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := mem_iUnion.mp (sub hx)
  obtain ⟨gf, hmem⟩ := mem_iUnion.mp hg
  let a : f := ⟨g, gf⟩
  refine mem_iUnion.mpr ⟨e.symm a, ?_⟩
  change (e (e.symm a)).val.val x ∈ T
  rw [e.apply_symm_apply]
  exact interior_subset hmem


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

private theorem centered_normals {n : ℕ} [NeZero n] (s : Simplex ℝ (Space n) n)
    (hc : s.incenter = 0) : ∃ u : Fin (n+1) → Space n,
    (∀ i, ‖u i‖ = 1) ∧ (∀ i x, s.signedInfDist i x = s.inradius - inner ℝ (u i) x) ∧
    (∀ i j, inner ℝ (u i) (s.points j - s.points i) = if j = i then 0 else s.height i) := by
  classical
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
  exact ⟨u, unit, offset, face⟩

private theorem weights_height {n : ℕ} [NeZero n] (s : Simplex ℝ (Space n) n) (i : Fin (n+1)) :
    s.excenterWeights ∅ i * s.height i = s.inradius := by
  have hw := s.excenterExists_empty.sum_excenterWeights_eq_one
  have h := s.signedInfDist_incenter i
  rw [s.incenter_eq_affineCombination, s.signedInfDist_affineCombination _ hw] at h
  simpa only [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub] using h

/-- In a regular centered simplex every vertex is at distance n times the inradius. -/
private theorem regular_radius {n : ℕ} [NeZero n] (s : Simplex ℝ (Space n) n)
    (reg : s.Equilateral) (hc : s.incenter = 0) :
    ∀ i, ‖s.points i‖ = (n:ℝ)*s.inradius := by
  classical
  obtain ⟨L,edges⟩ := reg
  obtain ⟨u, unit, _, face⟩ := centered_normals s hc
  let p := s.points
  let v (i : Fin (n+1)) := ∑ j, (p j - p i)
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
    simp only [p, face]
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
  have hcst (i) : C = ((n:ℝ)*s.height i)*s.height i := by
    have h := self i
    rw [scale, real_inner_smul_right, real_inner_self_eq_norm_sq, unit, one_pow, mul_one] at h
    exact (div_eq_iff (s.height_pos i).ne').mp h
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he (i j) : s.height i = s.height j := by
    have e : s.height i ^ 2 = s.height j ^ 2 := by
      apply mul_left_cancel₀ (ne_of_gt hn)
      nlinarith only [hcst i, hcst j]
    simpa only [abs_of_pos (s.height_pos i), abs_of_pos (s.height_pos j)] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp e

  let w := s.excenterWeights ∅
  have sw : ∑ i, w i = 1 := s.excenterExists_empty.sum_excenterWeights_eq_one
  have same (i j) : w i = w j := by
    apply mul_right_cancel₀ (s.height_pos i).ne'
    rw [show w i * s.height i = s.inradius from weights_height s i, he i j, weights_height]
  intro i
  have mass : ((n:ℝ)+1)*w i = 1 := by
    have hh : (∑ _ : Fin (n+1), w i) = 1 := by
      convert sw using 1
      exact Finset.sum_congr rfl fun j _ ↦ same i j
    simpa using hh
  have ht : s.height i = ((n:ℝ)+1)*s.inradius := by
    calc
      _ = (((n:ℝ)+1)*w i)*s.height i := by rw [mass, one_mul]
      _ = _ := by rw [mul_assoc, show w i * s.height i = s.inradius from weights_height s i]
  have bary := s.incenter_eq_affineCombination
  rw [hc, Finset.affineCombination_eq_linear_combination _ _ _ sw] at bary
  have bz : w i • (∑ j, p j) = 0 := by
    rw [Finset.smul_sum]
    convert bary.symm using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [same i j]
  have sumzero : (∑ j, p j) = 0 := (smul_eq_zero.mp bz).resolve_left (s.excenterWeights_empty_pos i).ne'
  have nv : ‖v i‖ = ((n:ℝ)+1)*‖p i‖ := by
    simp [v, Finset.sum_sub_distrib, sumzero]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, Nat.cast_add_one]
  have nv' : ‖v i‖ = (n:ℝ)*s.height i := by
    rw [scale, norm_smul, Real.norm_eq_abs, hcst i, mul_div_cancel_right₀ _ (s.height_pos i).ne',
      unit, mul_one, abs_of_pos (mul_pos hn (s.height_pos i))]
  change ‖p i‖ = _
  apply mul_left_cancel₀ (show ((n:ℝ)+1) ≠ 0 by positivity)
  rw [← nv, nv', ht]
  ring

/-- If all vertices lie in the sharp enclosing ball, their Gram matrix is forced. -/
private theorem sharp_gram {n : ℕ} [NeZero n] (s : Simplex ℝ (Space n) n)
    (hc : s.incenter = 0) (bound : ∀ i, ‖s.points i‖ ≤ (n:ℝ)*s.inradius) :
    ∀ i j, inner ℝ (s.points i) (s.points j) =
      if i = j then ((n:ℝ)*s.inradius)^2 else -(n:ℝ)*s.inradius^2 := by
  classical
  obtain ⟨u, unit, offset, _⟩ := centered_normals s hc
  let w := s.excenterWeights ∅
  have sw : ∑ i, w i = 1 := s.excenterExists_empty.sum_excenterWeights_eq_one
  have pos : 0 < (n:ℝ)+1 := by positivity
  have hd : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh i : s.height i = s.inradius + inner ℝ (-u i) (s.points i) := by
    have he := s.signedInfDist_apply_self i
    rw [offset] at he
    rw [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub]
    rw [inner_neg_left]
    linarith
  have hle i : s.height i ≤ ((n:ℝ)+1)*s.inradius := by
    have h := real_inner_le_norm (-u i) (s.points i)
    rw [norm_neg, unit, one_mul] at h
    linarith only [hh i, h, bound i]
  have lower i : 1 / ((n:ℝ)+1) ≤ w i := by
    apply (div_le_iff₀ pos).mpr
    apply le_of_mul_le_mul_right (a := s.inradius) _ s.inradius_pos
    have h := mul_le_mul_of_nonneg_left (hle i) (s.excenterWeights_empty_pos i).le
    change w i * s.height i ≤ w i * _ at h
    rw [show w i * s.height i = s.inradius from weights_height s i] at h
    linarith only [h]
  have avg : ∑ _ : Fin (n+1), (1/((n:ℝ)+1)) = 1 := by simp [pos.ne']
  have we i := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ lower k)).mp (avg.trans sw.symm) i
    (Finset.mem_univ i)
  have ht i : s.height i = ((n:ℝ)+1)*s.inradius := by
    have h : w i * s.height i = s.inradius := weights_height s i
    rw [← we, div_mul_eq_mul_div, one_mul] at h
    linarith only [(div_eq_iff pos.ne').mp h]
  have dot i : inner ℝ (-u i) (s.points i) = (n:ℝ)*s.inradius := by
    linarith only [ht i, hh i]
  have len i : ‖s.points i‖ = (n:ℝ)*s.inradius := by
    apply (bound i).antisymm
    simpa [dot, unit] using real_inner_le_norm (-u i) (s.points i)
  have vert i : s.points i = ((n:ℝ)*s.inradius) • (-u i) := by
    have h := (inner_eq_norm_mul_iff_real (x := -u i) (y := s.points i)).mp
      (by rw [dot, norm_neg, unit, len, one_mul])
    simpa [len,unit] using h.symm
  intro i j
  split_ifs with e
  · subst j
    rw [real_inner_self_eq_norm_sq, len]
  · have he := s.signedInfDist_apply_of_ne (Ne.symm e)
    rw [offset] at he
    rw [vert i, real_inner_smul_left, inner_neg_left]
    have hj : inner ℝ (u i) (s.points j) = s.inradius := by linarith
    rw [hj]
    ring

private theorem reflection_det {n : ℕ} {z : Space n} (hz : z ≠ 0) :
    LinearMap.det (ℝ ∙ z)ᗮ.reflection.toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hz, pow_one]

/-- Reflections align two lists with equal Gram matrices, preserving the
matches already made at every insertion. -/
private theorem align {n : ℕ} {I : Type*} [Fintype I] (a b : I → Space n)
    (gram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j)) :
    ∃ U : Space n ≃ₗᵢ[ℝ] Space n,
      (LinearMap.det U.toLinearMap = 1 ∨ LinearMap.det U.toLinearMap = -1) ∧
      ∀ i, U (a i) = b i := by
  classical
  suffices hh : ∀ f : Finset I, ∃ U : Space n ≃ₗᵢ[ℝ] Space n,
      (LinearMap.det U.toLinearMap = 1 ∨ LinearMap.det U.toLinearMap = -1) ∧
      ∀ i ∈ f, U (a i) = b i by
    obtain ⟨U,det,h⟩ := hh Finset.univ
    exact ⟨U,det,fun i ↦ h i (Finset.mem_univ i)⟩
  intro f
  induction f using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, Or.inl (by simp), by simp⟩
  | @insert i f _ ih =>
    obtain ⟨U,det,old⟩ := ih
    by_cases done : U (a i) = b i
    · exact ⟨U,det,fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ done) (old j)⟩
    let z := U (a i) - b i
    let F := (ℝ ∙ z)ᗮ.reflection
    have dd : LinearMap.det F.toLinearMap = -1 := reflection_det (sub_ne_zero.mpr done)
    have he : ‖U (a i)‖ = ‖b i‖ := by
      have h := gram i i
      simp only [real_inner_self_eq_norm_sq] at h
      simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    refine ⟨U.trans F, ?_, ?_⟩
    · change LinearMap.det (F.toLinearMap.comp U.toLinearMap) = 1 ∨ _
      have hh : LinearMap.det (U.trans F).toLinearMap =
          LinearMap.det F.toLinearMap * LinearMap.det U.toLinearMap :=
        LinearMap.det_comp _ _
      rcases det with hp | hm
      · right; rw [hh,dd,hp,mul_one]
      · left; rw [LinearMap.det_comp,dd,hm]; norm_num
    · intro j hj
      change F (U (a j)) = b j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact reflection_sub he
      · have fix : b j ∈ (ℝ ∙ z)ᗮ := by
          rw [mem_orthogonal_singleton_iff_inner_right]
          change inner ℝ (U (a i) - b i) (b j) = 0
          rw [inner_sub_left, ← old j h, U.inner_map_map, old j h, gram]
          exact sub_self _
        rw [old j h]
        exact reflection_mem_subspace_eq_self fix

private theorem simplex_congruent {n : ℕ} [NeZero n] (s t : Simplex ℝ (Space n) n)
    (hs : s.incenter = 0) (ht : t.incenter = 0) (hr : s.inradius = t.inradius)
    (bs : ∀ i, ‖s.points i‖ ≤ (n:ℝ)*s.inradius) (bt : ∀ i, ‖t.points i‖ ≤ (n:ℝ)*t.inradius) :
    ∃ U : Space n ≃ₗᵢ[ℝ] Space n, LinearMap.det U.toLinearMap = 1 ∧
      s.closedInterior ⊆ U ⁻¹' t.closedInterior := by
  classical
  have gs := sharp_gram s hs bs
  have gt := sharp_gram t ht bt
  obtain ⟨U,ds,he⟩ := align s.points t.points (fun i j ↦ by rw [gs,gt,hr])
  have lift (V : Space n ≃ₗᵢ[ℝ] Space n)
      (hv : ∀ i, V (s.points i) ∈ range t.points) :
      s.closedInterior ⊆ V ⁻¹' t.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior, ← Affine.Simplex.convexHull_eq_closedInterior]
    apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage V.toLinearMap)
    rintro _ ⟨i,rfl⟩
    exact subset_convexHull _ _ (hv i)
  rcases ds with ds | ds
  · exact ⟨U,ds,lift U fun i ↦ he i ▸ mem_range_self i⟩
  let i : Fin (n+1) := 0
  let j : Fin (n+1) := ⟨1, by have := NeZero.pos n; omega⟩
  have ij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [i,j] at this
  let z := t.points i - t.points j
  let F := (ℝ ∙ z)ᗮ.reflection
  have dd : LinearMap.det F.toLinearMap = -1 := reflection_det
    (sub_ne_zero.mpr (t.independent.injective.ne ij))
  have ne : ‖t.points i‖ = ‖t.points j‖ := by
    have h : inner ℝ (t.points i) (t.points i) = inner ℝ (t.points j) (t.points j) := by rw [gt,gt,if_pos rfl, if_pos rfl]
    simp only [real_inner_self_eq_norm_sq] at h
    simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp h
  have exch : F (t.points i) = t.points j := reflection_sub ne
  refine ⟨U.trans F, ?_, lift _ ?_⟩
  · change LinearMap.det (F.toLinearMap.comp U.toLinearMap) = 1
    rw [LinearMap.det_comp,dd,ds]; norm_num
  · intro k
    change F (U (s.points k)) ∈ range t.points
    rw [he]
    by_cases ki : k = i
    · exact ⟨j, by rw [ki,exch]⟩
    by_cases kj : k = j
    · refine ⟨i, ?_⟩
      rw [kj, ← exch]
      exact (Submodule.reflection_reflection _ _).symm
    have fix : t.points k ∈ (ℝ ∙ z)ᗮ := by
      rw [mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ (t.points i - t.points j) (t.points k) = 0
      rw [inner_sub_left,gt,gt,if_neg (Ne.symm ki),if_neg (Ne.symm kj), sub_self]
    exact ⟨k,(reflection_mem_subspace_eq_self fix).symm⟩

theorem OMA.solution : OMA.R_mo_211376_R1.H3 := by
  intro d _ s t reg hs ht hr
  classical
  have bs (i) := (regular_radius s reg hs i).le
  by_cases bt : ∀ i, ‖t.points i‖ ≤ (d:ℝ)*t.inradius
  · exact Or.inl (simplex_congruent s t hs ht hr bs bt)
  have hd : 2 ≤ d := by
    by_contra! small
    have one : d = 1 := by have := NeZero.pos d; omega
    subst d
    apply bt
    have rt : t.Equilateral := by
      refine ⟨dist (t.points 0) (t.points 1), ?_⟩
      intro i j ne
      fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
    exact fun i ↦ (regular_radius t rt ht i).le
  push Not at bt
  obtain ⟨j,far⟩ := bt
  have topen : (0 : Space d) ∈ interior t.closedInterior := by
    let P := ⋂ i, {x : Space d | 0 < t.signedInfDist i x}
    have op : IsOpen P := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (t.signedInfDist i).continuous
    have sub : P ⊆ t.closedInterior := by
      intro x hx
      apply (OMA.R_mo_211376_R1.closed_iff t x).mpr
      exact fun i ↦ (mem_iInter.mp hx i : 0 < t.signedInfDist i x).le
    apply (interior_maximal sub op)
    apply mem_iInter.mpr
    intro i
    change 0 < t.signedInfDist i 0
    rw [← ht, t.signedInfDist_incenter]
    exact t.inradius_pos
  have cv : Convex ℝ t.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have vj : t.points j ∈ t.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact subset_convexHull _ _ (mem_range_self j)
  obtain ⟨k,U,du,cover⟩ := proper_cover hd cv topen vj far
  refine Or.inr ⟨(d:ℝ)*t.inradius,k,U,du,?_,cover⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  apply convexHull_min _ (convex_closedBall ..)
  rintro _ ⟨i,rfl⟩
  simpa [hr] using bs i

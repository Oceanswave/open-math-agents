import OMAStatements.S_mo_165744
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of MathOverflow 165744

We construct an explicit counterexample in dimension `n = 2` on `Ω = Set.univ` with the
convex function `f(x) = ‖x‖` on `EuclideanSpace ℝ (Fin 2)`. Although `f` fails to be
differentiable at `0` (hence is not `C¹`), its classical second partial derivatives
`h i j x = ((δ_{ij} ‖x‖² - x_i x_j) / ‖x‖³)` (set to `0` at `x = 0`) are locally integrable
on `ℝ²` via the AM-GM bound `‖x‖⁻¹ ≤ |x₀|^{-1/2} |x₁|^{-1/2}`, and represent the
distributional Hessian `D_j D_i f` by integrating by parts on the smooth approximations
`f_ε(x) = √(‖x‖² + ε²)` and passing to the limit `ε = 1 / (k + 1) → 0` via dominated
convergence.
-/

namespace OMA.P_mo_165744

open MeasureTheory Filter Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Volume-preserving measurable equivalence `ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pairToE2 : ℝ × ℝ ≃ᵐ E2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma mp_pairToE2 : MeasurePreserving pairToE2 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

private lemma pairToE2_apply_zero (u v : ℝ) : (pairToE2 (u, v)) 0 = u := rfl

private lemma pairToE2_apply_one (u v : ℝ) : (pairToE2 (u, v)) 1 = v := rfl

private lemma e_zero_zero : (OMA.S_mo_165744.e (0 : Fin 2)) 0 = 1 := by
  simp [OMA.S_mo_165744.e]

private lemma e_zero_one : (OMA.S_mo_165744.e (0 : Fin 2)) 1 = 0 :=
  PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0) (1 : ℝ)

private lemma e_one_zero : (OMA.S_mo_165744.e (1 : Fin 2)) 0 = 0 :=
  PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1) (1 : ℝ)

private lemma e_one_one : (OMA.S_mo_165744.e (1 : Fin 2)) 1 = 1 := by
  simp [OMA.S_mo_165744.e]

private lemma pairToE2_eq_smul (u v : ℝ) :
    pairToE2 (u, v) = u • OMA.S_mo_165744.e 0 + v • OMA.S_mo_165744.e 1 := by
  ext k
  fin_cases k
  · simp [pairToE2_apply_zero, e_zero_zero, e_one_zero]
  · simp [pairToE2_apply_one, e_zero_one, e_one_one]

private lemma continuous_pairToE2 : Continuous pairToE2 := by
  have h : (pairToE2 : ℝ × ℝ → E2) = fun p =>
      p.1 • OMA.S_mo_165744.e 0 + p.2 • OMA.S_mo_165744.e 1 := by
    funext p
    exact pairToE2_eq_smul p.1 p.2
  rw [h]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma hasDerivAt_pairToE2_fst (u v : ℝ) :
    HasDerivAt (fun t : ℝ => pairToE2 (t, v)) (OMA.S_mo_165744.e 0) u := by
  have hfn : (fun t : ℝ => pairToE2 (t, v)) =
      fun t : ℝ => t • OMA.S_mo_165744.e 0 + v • OMA.S_mo_165744.e 1 :=
    funext fun t => pairToE2_eq_smul t v
  rw [hfn]
  simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (OMA.S_mo_165744.e 0)).add_const
    (v • OMA.S_mo_165744.e 1)

private lemma hasDerivAt_pairToE2_snd (u v : ℝ) :
    HasDerivAt (fun t : ℝ => pairToE2 (u, t)) (OMA.S_mo_165744.e 1) v := by
  have hfn : (fun t : ℝ => pairToE2 (u, t)) =
      fun t : ℝ => u • OMA.S_mo_165744.e 0 + t • OMA.S_mo_165744.e 1 :=
    funext fun t => pairToE2_eq_smul u t
  rw [hfn]
  simpa only [one_smul] using ((hasDerivAt_id' v).smul_const (OMA.S_mo_165744.e 1)).const_add
    (u • OMA.S_mo_165744.e 0)

private lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_pairToE2 (u v : ℝ) : ‖pairToE2 (u, v)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [norm_sq_E2, pairToE2_apply_zero, pairToE2_apply_one]

/-- Smooth regularization `f_ε(x) = √(‖x‖² + ε²)`. -/
private noncomputable def fEps (ε : ℝ) (x : E2) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

/-- First partial derivative of `f_ε`: `∂_j f_ε(x) = x_j / √(‖x‖² + ε²)`. -/
private noncomputable def dfEps (ε : ℝ) (j : Fin 2) (x : E2) : ℝ :=
  x j / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

/-- Second partial derivative of `f_ε`. -/
private noncomputable def hEps (ε : ℝ) (i j : Fin 2) (x : E2) : ℝ :=
  ((if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j) /
    (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3

/-- Classical Hessian of `x ↦ ‖x‖` on `ℝ²`, extended by `0` at the origin. -/
noncomputable def hess (i j : Fin 2) (x : E2) : ℝ :=
  if x = 0 then 0
  else ((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j) / ‖x‖ ^ 3

private lemma r2_pos {ε : ℝ} (hε : 0 < ε) (x : E2) : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)

private lemma continuous_fEps (ε : ℝ) : Continuous (fEps ε) :=
  Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

private lemma continuous_dfEps {ε : ℝ} (hε : 0 < ε) (j : Fin 2) : Continuous (dfEps ε j) :=
  (PiLp.continuous_apply 2 _ j).div (continuous_fEps ε) fun x =>
    ne_of_gt (Real.sqrt_pos.mpr (r2_pos hε x))

private lemma continuous_hEps {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) : Continuous (hEps ε i j) := by
  have hnum : Continuous (fun x : E2 =>
      (if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j) :=
    (continuous_const.mul ((continuous_norm.pow 2).add continuous_const)).sub
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))
  refine hnum.div ((continuous_fEps ε).pow 3) fun x => ?_
  exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (r2_pos hε x)))

private lemma measurable_hess (i j : Fin 2) : Measurable (hess i j) := by
  have hnum : Measurable (fun x : E2 =>
      (if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j) :=
    (measurable_const.mul (continuous_norm.measurable.pow_const 2)).sub
      ((PiLp.continuous_apply 2 _ i).measurable.mul (PiLp.continuous_apply 2 _ j).measurable)
  exact Measurable.ite (measurableSet_singleton (0 : E2)) measurable_const
    (hnum.div (continuous_norm.measurable.pow_const 3))

private lemma hasDerivAt_fEps_fst {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => fEps ε (pairToE2 (t, v))) (dfEps ε 0 (pairToE2 (u, v))) u := by
  have hfn : (fun t : ℝ => fEps ε (pairToE2 (t, v))) =
      fun t : ℝ => Real.sqrt (t ^ 2 + v ^ 2 + ε ^ 2) := by
    funext t
    simp only [fEps, norm_sq_pairToE2]
  rw [hfn]
  have hr2 : 0 < u ^ 2 + v ^ 2 + ε ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + v ^ 2 + ε ^ 2) (2 * u) u := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 u
    exact (hp.add_const (v ^ 2)).add_const (ε ^ 2)
  have h2 := (Real.hasDerivAt_sqrt (ne_of_gt hr2)).comp u h1
  refine h2.congr_deriv ?_
  simp only [dfEps, pairToE2_apply_zero, norm_sq_pairToE2]
  have hr : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2)
  field_simp [hr]

private lemma hasDerivAt_fEps_snd {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => fEps ε (pairToE2 (u, t))) (dfEps ε 1 (pairToE2 (u, v))) v := by
  have hfn : (fun t : ℝ => fEps ε (pairToE2 (u, t))) =
      fun t : ℝ => Real.sqrt (u ^ 2 + t ^ 2 + ε ^ 2) := by
    funext t
    simp only [fEps, norm_sq_pairToE2]
  rw [hfn]
  have hr2 : 0 < u ^ 2 + v ^ 2 + ε ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2 + ε ^ 2) (2 * v) v := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 v
    exact (hp.const_add (u ^ 2)).add_const (ε ^ 2)
  have h2 := (Real.hasDerivAt_sqrt (ne_of_gt hr2)).comp v h1
  refine h2.congr_deriv ?_
  simp only [dfEps, pairToE2_apply_one, norm_sq_pairToE2]
  have hr : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2)
  field_simp [hr]

private lemma hasDerivAt_dfEps_fst {ε : ℝ} (hε : 0 < ε) (j : Fin 2) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => dfEps ε j (pairToE2 (t, v)))
      (hEps ε 0 j (pairToE2 (u, v))) u := by
  have hr2 : 0 < u ^ 2 + v ^ 2 + ε ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hr2
  have hr_ne : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt hr_pos
  have hden : HasDerivAt (fun t : ℝ => fEps ε (pairToE2 (t, v)))
      (dfEps ε 0 (pairToE2 (u, v))) u := hasDerivAt_fEps_fst hε u v
  fin_cases j
  · change HasDerivAt (fun t : ℝ => dfEps ε 0 (pairToE2 (t, v)))
      (hEps ε 0 0 (pairToE2 (u, v))) u
    have hfn : (fun t : ℝ => dfEps ε 0 (pairToE2 (t, v))) =
        fun t : ℝ => t / fEps ε (pairToE2 (t, v)) := by
      funext t; rfl
    rw [hfn]
    have hd := (hasDerivAt_id' u).fun_div hden (by simpa only [fEps, norm_sq_pairToE2] using hr_ne)
    refine hd.congr_deriv ?_
    simp only [hEps, dfEps, fEps, pairToE2_apply_zero, norm_sq_pairToE2, ↓reduceIte, one_mul]
    have hmul : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) * Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) =
        u ^ 2 + v ^ 2 + ε ^ 2 := Real.mul_self_sqrt hr2.le
    set s := Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2)
    have h1 : (s - u * (u / s)) / s ^ 2 = (s * s - u * u) / s ^ 3 := by
      have hs : s ≠ 0 := hr_ne
      rw [div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 3 hs)]
      have h2 : (s - u * (u / s)) * s = s * s - u * u := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hs]
      calc (s - u * (u / s)) * s ^ 3 = ((s - u * (u / s)) * s) * s ^ 2 := by ring
        _ = (s * s - u * u) * s ^ 2 := by rw [h2]
    simpa only [hmul] using h1
  · change HasDerivAt (fun t : ℝ => dfEps ε 1 (pairToE2 (t, v)))
      (hEps ε 0 1 (pairToE2 (u, v))) u
    have hfn : (fun t : ℝ => dfEps ε 1 (pairToE2 (t, v))) =
        fun t : ℝ => v / fEps ε (pairToE2 (t, v)) := by
      funext t; rfl
    rw [hfn]
    have hd := (hasDerivAt_const u v).fun_div hden
      (by simpa only [fEps, norm_sq_pairToE2] using hr_ne)
    refine hd.congr_deriv ?_
    simp only [hEps, dfEps, fEps, pairToE2_apply_zero, pairToE2_apply_one, norm_sq_pairToE2]
    rw [if_neg (by decide)]
    field_simp [hr_ne]
    ring

private lemma hasDerivAt_dfEps_snd {ε : ℝ} (hε : 0 < ε) (j : Fin 2) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => dfEps ε j (pairToE2 (u, t)))
      (hEps ε 1 j (pairToE2 (u, v))) v := by
  have hr2 : 0 < u ^ 2 + v ^ 2 + ε ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hr2
  have hr_ne : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt hr_pos
  have hden : HasDerivAt (fun t : ℝ => fEps ε (pairToE2 (u, t)))
      (dfEps ε 1 (pairToE2 (u, v))) v := hasDerivAt_fEps_snd hε u v
  fin_cases j
  · change HasDerivAt (fun t : ℝ => dfEps ε 0 (pairToE2 (u, t)))
      (hEps ε 1 0 (pairToE2 (u, v))) v
    have hfn : (fun t : ℝ => dfEps ε 0 (pairToE2 (u, t))) =
        fun t : ℝ => u / fEps ε (pairToE2 (u, t)) := by
      funext t; rfl
    rw [hfn]
    have hd := (hasDerivAt_const v u).fun_div hden
      (by simpa only [fEps, norm_sq_pairToE2] using hr_ne)
    refine hd.congr_deriv ?_
    simp only [hEps, dfEps, fEps, pairToE2_apply_zero, pairToE2_apply_one, norm_sq_pairToE2]
    rw [if_neg (by decide)]
    field_simp [hr_ne]
    ring
  · change HasDerivAt (fun t : ℝ => dfEps ε 1 (pairToE2 (u, t)))
      (hEps ε 1 1 (pairToE2 (u, v))) v
    have hfn : (fun t : ℝ => dfEps ε 1 (pairToE2 (u, t))) =
        fun t : ℝ => t / fEps ε (pairToE2 (u, t)) := by
      funext t; rfl
    rw [hfn]
    have hd := (hasDerivAt_id' v).fun_div hden (by simpa only [fEps, norm_sq_pairToE2] using hr_ne)
    refine hd.congr_deriv ?_
    simp only [hEps, dfEps, fEps, pairToE2_apply_one, norm_sq_pairToE2, ↓reduceIte, one_mul]
    have hmul : Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) * Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2) =
        u ^ 2 + v ^ 2 + ε ^ 2 := Real.mul_self_sqrt hr2.le
    set s := Real.sqrt (u ^ 2 + v ^ 2 + ε ^ 2)
    have h1 : (s - v * (v / s)) / s ^ 2 = (s * s - v * v) / s ^ 3 := by
      have hs : s ≠ 0 := hr_ne
      rw [div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 3 hs)]
      have h2 : (s - v * (v / s)) * s = s * s - v * v := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hs]
      calc (s - v * (v / s)) * s ^ 3 = ((s - v * (v / s)) * s) * s ^ 2 := by ring
        _ = (s * s - v * v) * s ^ 2 := by rw [h2]
    simpa only [hmul] using h1

private lemma hasCompactSupport_slice_fst {ψ : E2 → ℝ} (hψ : HasCompactSupport ψ) (v : ℝ) :
    HasCompactSupport (fun t : ℝ => ψ (pairToE2 (t, v))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp hψ.isCompact.isBounded
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x := (0 : ℝ)) (r := R))
    fun t ht => ?_
  have hmem : pairToE2 (t, v) ∈ Metric.closedBall (0 : E2) R := hR (subset_tsupport ψ ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  calc ‖t‖ = ‖(pairToE2 (t, v)) 0‖ := rfl
    _ ≤ ‖pairToE2 (t, v)‖ := PiLp.norm_apply_le (pairToE2 (t, v)) 0
    _ ≤ R := hmem

private lemma hasCompactSupport_slice_snd {ψ : E2 → ℝ} (hψ : HasCompactSupport ψ) (u : ℝ) :
    HasCompactSupport (fun t : ℝ => ψ (pairToE2 (u, t))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp hψ.isCompact.isBounded
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x := (0 : ℝ)) (r := R))
    fun t ht => ?_
  have hmem : pairToE2 (u, t) ∈ Metric.closedBall (0 : E2) R := hR (subset_tsupport ψ ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  calc ‖t‖ = ‖(pairToE2 (u, t)) 1‖ := rfl
    _ ≤ ‖pairToE2 (u, t)‖ := PiLp.norm_apply_le (pairToE2 (u, t)) 1
    _ ≤ R := hmem

private lemma ibp_coord_zero {g g' ψ : E2 → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ)
    (hderiv : ∀ u v : ℝ, HasDerivAt (fun t : ℝ => g (pairToE2 (t, v)))
      (g' (pairToE2 (u, v))) u) :
    ∫ x : E2, g x * fderiv ℝ ψ x (OMA.S_mo_165744.e 0) = - ∫ x : E2, g' x * ψ x := by
  let ψ' : E2 → ℝ := fun x => fderiv ℝ ψ x (OMA.S_mo_165744.e 0)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ'_cont : Continuous ψ' :=
    (hψ_cd.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hψ'_cs : HasCompactSupport ψ' := hψ_cs.fderiv_apply ℝ (OMA.S_mo_165744.e 0)
  have hL_int : Integrable (fun x : E2 => g x * ψ' x) volume :=
    (hg.mul hψ'_cont).integrable_of_hasCompactSupport (hψ'_cs.mul_left)
  have hR_int : Integrable (fun x : E2 => g' x * ψ x) volume :=
    (hg'.mul hψ_cont).integrable_of_hasCompactSupport (hψ_cs.mul_left)
  have hL_prod : Integrable (fun p : ℝ × ℝ => g (pairToE2 p) * ψ' (pairToE2 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp_pairToE2.integrable_comp_emb pairToE2.measurableEmbedding).mpr hL_int
  have hR_prod : Integrable (fun p : ℝ × ℝ => g' (pairToE2 p) * ψ (pairToE2 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp_pairToE2.integrable_comp_emb pairToE2.measurableEmbedding).mpr hR_int
  rw [← mp_pairToE2.integral_comp' (fun x => g x * ψ' x),
      ← mp_pairToE2.integral_comp' (fun x => g' x * ψ x),
      Measure.volume_eq_prod, integral_prod_symm _ hL_prod, integral_prod_symm _ hR_prod,
      ← integral_neg]
  congr 1
  funext v
  have hslice : Continuous (fun t : ℝ => pairToE2 (t, v)) :=
    continuous_pairToE2.comp (continuous_id.prodMk continuous_const)
  have hψv_cs := hasCompactSupport_slice_fst hψ_cs v
  have hψ'v_cs := hasCompactSupport_slice_fst hψ'_cs v
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ => hderiv u v)
    (fun u _ => ((hψ_cd.differentiable_one) (pairToE2 (u, v))).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_pairToE2_fst u v))
    (((hg.comp hslice).mul (hψ'_cont.comp hslice)).integrable_of_hasCompactSupport hψ'v_cs.mul_left)
    (((hg'.comp hslice).mul (hψ_cont.comp hslice)).integrable_of_hasCompactSupport hψv_cs.mul_left)
    (((hg.comp hslice).mul (hψ_cont.comp hslice)).integrable_of_hasCompactSupport hψv_cs.mul_left)

private lemma ibp_coord_one {g g' ψ : E2 → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ)
    (hderiv : ∀ u v : ℝ, HasDerivAt (fun t : ℝ => g (pairToE2 (u, t)))
      (g' (pairToE2 (u, v))) v) :
    ∫ x : E2, g x * fderiv ℝ ψ x (OMA.S_mo_165744.e 1) = - ∫ x : E2, g' x * ψ x := by
  let ψ' : E2 → ℝ := fun x => fderiv ℝ ψ x (OMA.S_mo_165744.e 1)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ'_cont : Continuous ψ' :=
    (hψ_cd.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hψ'_cs : HasCompactSupport ψ' := hψ_cs.fderiv_apply ℝ (OMA.S_mo_165744.e 1)
  have hL_int : Integrable (fun x : E2 => g x * ψ' x) volume :=
    (hg.mul hψ'_cont).integrable_of_hasCompactSupport (hψ'_cs.mul_left)
  have hR_int : Integrable (fun x : E2 => g' x * ψ x) volume :=
    (hg'.mul hψ_cont).integrable_of_hasCompactSupport (hψ_cs.mul_left)
  have hL_prod : Integrable (fun p : ℝ × ℝ => g (pairToE2 p) * ψ' (pairToE2 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp_pairToE2.integrable_comp_emb pairToE2.measurableEmbedding).mpr hL_int
  have hR_prod : Integrable (fun p : ℝ × ℝ => g' (pairToE2 p) * ψ (pairToE2 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp_pairToE2.integrable_comp_emb pairToE2.measurableEmbedding).mpr hR_int
  rw [← mp_pairToE2.integral_comp' (fun x => g x * ψ' x),
      ← mp_pairToE2.integral_comp' (fun x => g' x * ψ x),
      Measure.volume_eq_prod, integral_prod _ hL_prod, integral_prod _ hR_prod,
      ← integral_neg]
  congr 1
  funext u
  have hslice : Continuous (fun t : ℝ => pairToE2 (u, t)) :=
    continuous_pairToE2.comp (continuous_const.prodMk continuous_id)
  have hψu_cs := hasCompactSupport_slice_snd hψ_cs u
  have hψ'u_cs := hasCompactSupport_slice_snd hψ'_cs u
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun v _ => hderiv u v)
    (fun v _ => ((hψ_cd.differentiable_one) (pairToE2 (u, v))).hasFDerivAt.comp_hasDerivAt v
      (hasDerivAt_pairToE2_snd u v))
    (((hg.comp hslice).mul (hψ'_cont.comp hslice)).integrable_of_hasCompactSupport hψ'u_cs.mul_left)
    (((hg'.comp hslice).mul (hψ_cont.comp hslice)).integrable_of_hasCompactSupport hψu_cs.mul_left)
    (((hg.comp hslice).mul (hψ_cont.comp hslice)).integrable_of_hasCompactSupport hψu_cs.mul_left)

private lemma ibp_fEps {ε : ℝ} (hε : 0 < ε) (i j : Fin 2)
    {φ : E2 → ℝ} (hφ2 : ContDiff ℝ 2 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x : E2, fEps ε x * OMA.S_mo_165744.d2 φ i j x = ∫ x : E2, hEps ε i j x * φ x := by
  have hφ1 : ContDiff ℝ 1 φ :=
    hφ2.of_le (show (1 : WithTop ℕ∞) ≤ 2 from by rw [← one_add_one_eq_two]; exact le_self_add)
  have hφi_cd : ContDiff ℝ 1 (fun y : E2 => fderiv ℝ φ y (OMA.S_mo_165744.e i)) := by
    have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := (one_add_one_eq_two).le
    exact (hφ2.fderiv_right h12).clm_apply contDiff_const
  have hφi_cs : HasCompactSupport (fun y : E2 => fderiv ℝ φ y (OMA.S_mo_165744.e i)) :=
    hφ_cs.fderiv_apply ℝ (OMA.S_mo_165744.e i)
  have step1 : ∫ x : E2, fEps ε x * OMA.S_mo_165744.d2 φ i j x =
      - ∫ x : E2, dfEps ε j x * fderiv ℝ φ x (OMA.S_mo_165744.e i) := by
    fin_cases j
    · exact ibp_coord_zero (continuous_fEps ε) (continuous_dfEps hε 0) hφi_cd hφi_cs
        (hasDerivAt_fEps_fst hε)
    · exact ibp_coord_one (continuous_fEps ε) (continuous_dfEps hε 1) hφi_cd hφi_cs
        (hasDerivAt_fEps_snd hε)
  have step2 : ∫ x : E2, dfEps ε j x * fderiv ℝ φ x (OMA.S_mo_165744.e i) =
      - ∫ x : E2, hEps ε i j x * φ x := by
    fin_cases i
    · exact ibp_coord_zero (continuous_dfEps hε j) (continuous_hEps hε 0 j) hφ1 hφ_cs
        (hasDerivAt_dfEps_fst hε j)
    · exact ibp_coord_one (continuous_dfEps hε j) (continuous_hEps hε 1 j) hφ1 hφ_cs
        (hasDerivAt_dfEps_snd hε j)
  rw [step1, step2, neg_neg]

/- Dominator `dom R x = 1_{[-R, R]^2}(x) * |x 0|^{-1/2} * |x 1|^{-1/2}` and its integrability. -/

private noncomputable def dom (R : ℝ) (x : E2) : ℝ :=
  if |x 0| ≤ R ∧ |x 1| ≤ R then |x 0| ^ (-1 / 2 : ℝ) * |x 1| ^ (-1 / 2 : ℝ) else 0

private lemma integrableOn_abs_rpow_neg_half (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-R) R) volume := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc 0 R) volume := by
    have hpos' : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Icc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp h1
    refine hpos'.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [abs_of_nonneg ht.1]
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-R) 0) volume := by
    have h2 : IntervalIntegrable (fun t : ℝ => (-t) ^ (-1 / 2 : ℝ)) volume (-R) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_zero, neg_neg] using h1.symm
    have hneg' : IntegrableOn (fun t : ℝ => (-t) ^ (-1 / 2 : ℝ)) (Set.Icc (-R) 0) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
    refine hneg'.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [abs_of_nonpos ht.2]
  rw [← Set.Icc_union_Icc_eq_Icc (by linarith : -R ≤ 0) hR]
  exact hneg.union hpos

private lemma integrable_dom (R : ℝ) (hR : 0 ≤ R) : Integrable (dom R) volume := by
  let g1 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun t : ℝ => |t| ^ (-1 / 2 : ℝ))
  have hg1 : Integrable g1 volume :=
    (integrableOn_abs_rpow_neg_half R hR).integrable_indicator measurableSet_Icc
  have hprod : Integrable (fun p : ℝ × ℝ => g1 p.1 * g1 p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hg1.mul_prod hg1
  refine (mp_pairToE2.integrable_comp_emb pairToE2.measurableEmbedding).mp ?_
  refine hprod.congr (ae_of_all volume fun p => ?_)
  simp only [Function.comp_apply, dom, g1, abs_le]
  by_cases h1 : p.1 ∈ Set.Icc (-R) R <;> by_cases h2 : p.2 ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, if_pos ⟨Set.mem_Icc.mp h1, Set.mem_Icc.mp h2⟩]
    rfl
  · rw [Set.indicator_of_notMem h2, mul_zero, if_neg (fun h => h2 h.2)]
  · rw [Set.indicator_of_notMem h1, zero_mul, if_neg (fun h => h1 h.1)]
  · rw [Set.indicator_of_notMem h1, zero_mul, if_neg (fun h => h1 h.1)]

private lemma ae_coords_ne_zero : ∀ᵐ x : E2, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  have h0 : volume ({0} ×ˢ Set.univ : Set (ℝ × ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have h1 : volume (Set.univ ×ˢ {0} : Set (ℝ × ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hunion : volume (({0} ×ˢ Set.univ : Set (ℝ × ℝ)) ∪ (Set.univ ×ˢ {0})) = 0 :=
    measure_union_null h0 h1
  have hsub : {p : ℝ × ℝ | ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)} ⊆
      ({0} ×ˢ Set.univ : Set (ℝ × ℝ)) ∪ (Set.univ ×ˢ {0}) := by
    rintro ⟨u, v⟩ hp
    change ¬ (u ≠ 0 ∧ v ≠ 0) at hp
    by_cases hu : u = 0
    · exact Or.inl ⟨hu, trivial⟩
    · have hv : v = 0 := by
        by_contra hvn
        exact hp ⟨hu, hvn⟩
      exact Or.inr ⟨trivial, hv⟩
  have hae_pair : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null hsub hunion
  have hpre : pairToE2 ⁻¹' {x : E2 | ¬ (x 0 ≠ 0 ∧ x 1 ≠ 0)} =
      {p : ℝ × ℝ | ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)} := rfl
  have hset : {x : E2 | ¬ (x 0 ≠ 0 ∧ x 1 ≠ 0)} = {x : E2 | x 0 = 0} ∪ {x : E2 | x 1 = 0} := by
    ext x
    change ¬ (x 0 ≠ 0 ∧ x 1 ≠ 0) ↔ x 0 = 0 ∨ x 1 = 0
    simp only [not_and_or, not_ne_iff]
  have hmeas : MeasurableSet {x : E2 | ¬ (x 0 ≠ 0 ∧ x 1 ≠ 0)} := by
    rw [hset]
    exact ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).union
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)).measurableSet
  rw [ae_iff, ← mp_pairToE2.measure_preimage hmeas.nullMeasurableSet, hpre]
  exact ae_iff.mp hae_pair

private lemma inv_norm_le_prod_rpow {x : E2} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    1 / ‖x‖ ≤ |x 0| ^ (-1 / 2 : ℝ) * |x 1| ^ (-1 / 2 : ℝ) := by
  have ha0 : 0 < |x 0| := abs_pos.mpr hx0
  have ha1 : 0 < |x 1| := abs_pos.mpr hx1
  have hsq : |x 0| * |x 1| ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_E2]
    have h0 : |x 0| ^ 2 = (x 0) ^ 2 := sq_abs (x 0)
    have h1 : |x 1| ^ 2 = (x 1) ^ 2 := sq_abs (x 1)
    nlinarith [sq_nonneg (|x 0| - |x 1|)]
  have hsqrt : Real.sqrt |x 0| * Real.sqrt |x 1| ≤ ‖x‖ := by
    calc Real.sqrt |x 0| * Real.sqrt |x 1|
        = Real.sqrt (|x 0| * |x 1|) := (Real.sqrt_mul ha0.le |x 1|).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have hprod_pos : 0 < Real.sqrt |x 0| * Real.sqrt |x 1| :=
    mul_pos (Real.sqrt_pos.mpr ha0) (Real.sqrt_pos.mpr ha1)
  have hinv : 1 / ‖x‖ ≤ (Real.sqrt |x 0|)⁻¹ * (Real.sqrt |x 1|)⁻¹ := by
    rw [one_div, ← mul_inv]
    exact inv_anti₀ hprod_pos hsqrt
  simpa only [Real.sqrt_eq_rpow, ← Real.rpow_neg ha0.le, ← Real.rpow_neg ha1.le, neg_div] using hinv

private lemma abs_hEps_le_two_div_norm {ε : ℝ} (_hε : 0 ≤ ε) (i j : Fin 2)
    {x : E2} (hx : x ≠ 0) : |hEps ε i j x| ≤ 2 / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr2 : 0 < ‖x‖ ^ 2 + ε ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx_pos) (sq_nonneg ε)
  have hr_pos : 0 < Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hr2
  have hx_le_r : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := by
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hxi : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hxj : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hprod : |x i * x j| ≤ ‖x‖ ^ 2 + ε ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_nonneg ε]
  have hterm : |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2)| ≤ ‖x‖ ^ 2 + ε ^ 2 := by
    split_ifs <;> simp [abs_of_pos hr2, hr2.le]
  have hnum : |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j| ≤
      2 * (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hr2.le]
    calc |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j|
        ≤ |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2)| + |x i * x j| := abs_sub _ _
      _ ≤ (‖x‖ ^ 2 + ε ^ 2) + (‖x‖ ^ 2 + ε ^ 2) := add_le_add hterm hprod
      _ = 2 * (‖x‖ ^ 2 + ε ^ 2) := by ring
  rw [hEps, abs_div, abs_of_pos (pow_pos hr_pos 3)]
  calc |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j| /
          (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3
      ≤ (2 * (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hr_pos.le 3)
    _ = 2 / Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := by
        have hr_ne : Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt hr_pos
        field_simp [hr_ne]
    _ ≤ 2 / ‖x‖ := div_le_div_of_nonneg_left (by norm_num) hx_pos hx_le_r

private lemma abs_hess_le_two_div_norm (i j : Fin 2) {x : E2} (hx : x ≠ 0) :
    |hess i j x| ≤ 2 / ‖x‖ := by
  have heq : hess i j x = hEps 0 i j x := by
    simp only [hess, hEps, if_neg hx, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_sq (norm_nonneg x)]
  rw [heq]
  exact abs_hEps_le_two_div_norm le_rfl i j hx

lemma locallyIntegrableOn_hess (i j : Fin 2) :
    LocallyIntegrableOn (hess i j) Set.univ volume := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp hK.isBounded
  let R : ℝ := max R0 0
  have hR : 0 ≤ R := le_max_right R0 0
  refine (((integrable_dom R hR).const_mul 2).integrableOn (s := K)).mono'
    (measurable_hess i j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae ae_coords_ne_zero,
    ae_restrict_mem hK.isClosed.measurableSet] with x hx hxK
  have hmem : x ∈ Metric.closedBall (0 : E2) R0 := hR0 hxK
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h0R : |x 0| ≤ R :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans
      (hmem.trans (le_max_left R0 0))
  have h1R : |x 1| ≤ R :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans
      (hmem.trans (le_max_left R0 0))
  have hx_ne : x ≠ 0 := fun h => hx.1 (by simp [h])
  rw [Real.norm_eq_abs, dom, if_pos ⟨h0R, h1R⟩]
  calc |hess i j x| ≤ 2 / ‖x‖ := abs_hess_le_two_div_norm i j hx_ne
    _ = 2 * (1 / ‖x‖) := by ring
    _ ≤ 2 * (|x 0| ^ (-1 / 2 : ℝ) * |x 1| ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (inv_norm_le_prod_rpow hx.1 hx.2) (by norm_num)

lemma dist_hess_eq (i j : Fin 2) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x in Set.univ, ‖x‖ * OMA.S_mo_165744.d2 φ i j x = ∫ x in Set.univ, hess i j x * φ x := by
  rw [setIntegral_univ, setIntegral_univ]
  have hφ2 : ContDiff ℝ 2 φ :=
    hφ.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop (le_refl _) 2)
  have hφ_cont : Continuous φ := hφ2.continuous
  have hd2_cont : Continuous (OMA.S_mo_165744.d2 φ i j) := by
    have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := (one_add_one_eq_two).le
    have hφi : ContDiff ℝ 1 (fun y : E2 => fderiv ℝ φ y (OMA.S_mo_165744.e i)) :=
      (hφ2.fderiv_right h12).clm_apply contDiff_const
    exact (hφi.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hd2_cs : HasCompactSupport (OMA.S_mo_165744.d2 φ i j) :=
    (hφ_cs.fderiv_apply ℝ (OMA.S_mo_165744.e i)).fderiv_apply ℝ (OMA.S_mo_165744.e j)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by positivity
  have hε_le_one : ∀ k : ℕ, ε k ≤ 1 := fun k =>
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h_eq : ∀ k : ℕ, ∫ x : E2, fEps (ε k) x * OMA.S_mo_165744.d2 φ i j x =
      ∫ x : E2, hEps (ε k) i j x * φ x :=
    fun k => ibp_fEps (hε_pos k) i j hφ2 hφ_cs
  have hLHS : Tendsto (fun k : ℕ => ∫ x : E2, fEps (ε k) x * OMA.S_mo_165744.d2 φ i j x)
      atTop (𝓝 (∫ x : E2, ‖x‖ * OMA.S_mo_165744.d2 φ i j x)) := by
    let bL : E2 → ℝ := fun x => (‖x‖ + 1) * |OMA.S_mo_165744.d2 φ i j x|
    have hbL_int : Integrable bL volume := by
      have hcs : HasCompactSupport (fun x : E2 => |OMA.S_mo_165744.d2 φ i j x|) :=
        hd2_cs.comp_left abs_zero
      exact ((continuous_norm.add continuous_const).mul
        (Real.uniformContinuous_abs.continuous.comp hd2_cont)).integrable_of_hasCompactSupport
        hcs.mul_left
    refine tendsto_integral_of_dominated_convergence bL
      (fun k => ((continuous_fEps (ε k)).mul hd2_cont).aestronglyMeasurable) hbL_int
      (fun k => ae_of_all volume fun x => ?_) (ae_of_all volume fun x => ?_)
    · simp only [fEps, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsq : ‖x‖ ^ 2 + (ε k) ^ 2 ≤ (‖x‖ + 1) ^ 2 := by
        have h1 : (ε k) ^ 2 ≤ 1 := by nlinarith [hε_pos k, hε_le_one k]
        nlinarith [norm_nonneg x]
      calc Real.sqrt (‖x‖ ^ 2 + (ε k) ^ 2)
          ≤ Real.sqrt ((‖x‖ + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖x‖ + 1 := Real.sqrt_sq (by linarith [norm_nonneg x])
    · have h1 : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.add (hε_lim.pow 2)
      have h2 : Tendsto (fun k : ℕ => fEps (ε k) x) atTop (𝓝 ‖x‖) := by
        simp only [fEps]
        simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), add_zero,
          Real.sqrt_sq (norm_nonneg x)] using
          (Real.continuous_sqrt.tendsto _).comp h1
      exact h2.mul tendsto_const_nhds
  have hRHS : Tendsto (fun k : ℕ => ∫ x : E2, hEps (ε k) i j x * φ x)
      atTop (𝓝 (∫ x : E2, hess i j x * φ x)) := by
    obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp hφ_cs.isCompact.isBounded
    let R : ℝ := max R0 0
    have hR : 0 ≤ R := le_max_right R0 0
    obtain ⟨M0, hM0⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
    let M : ℝ := max M0 0
    have hM_nonneg : 0 ≤ M := le_max_right M0 0
    have hφ_bound : ∀ x : E2, |φ x| ≤ M := fun x => by
      by_cases hx : x ∈ tsupport φ
      · have hle : |φ x| ≤ M0 := by simpa only [Real.norm_eq_abs] using hM0 x hx
        exact hle.trans (le_max_left M0 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact hM_nonneg
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * M) * dom R x)
      (fun k => ((continuous_hEps (hε_pos k) i j).mul hφ_cont).aestronglyMeasurable)
      ((integrable_dom R hR).const_mul (2 * M))
      (fun k => ?_) ?_
    · filter_upwards [ae_coords_ne_zero] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hmem : x ∈ tsupport φ
      · have hball : x ∈ Metric.closedBall (0 : E2) R0 := hR0 hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have h0R : |x 0| ≤ R :=
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans
            (hball.trans (le_max_left R0 0))
        have h1R : |x 1| ≤ R :=
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans
            (hball.trans (le_max_left R0 0))
        have hx_ne : x ≠ 0 := fun h => hx.1 (by simp [h])
        rw [dom, if_pos ⟨h0R, h1R⟩]
        calc |hEps (ε k) i j x| * |φ x|
            ≤ (2 / ‖x‖) * M :=
              mul_le_mul (abs_hEps_le_two_div_norm (hε_pos k).le i j hx_ne) (hφ_bound x)
                (abs_nonneg _) (by positivity)
          _ = (2 * M) * (1 / ‖x‖) := by ring
          _ ≤ (2 * M) * (|x 0| ^ (-1 / 2 : ℝ) * |x 1| ^ (-1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_norm_le_prod_rpow hx.1 hx.2) (by positivity)
      · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero, mul_zero]
        have hdom_nonneg : 0 ≤ dom R x := by
          unfold dom
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (abs_nonneg _) _)
          · exact le_rfl
        exact mul_nonneg (by positivity) hdom_nonneg
    · filter_upwards [ae_coords_ne_zero] with x hx
      have hx_ne : x ≠ 0 := fun h => hx.1 (by simp [h])
      have h1 : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
          tendsto_const_nhds.add (hε_lim.pow 2)
      have hnum : Tendsto (fun k : ℕ =>
          (if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + (ε k) ^ 2) - x i * x j)
          atTop (𝓝 ((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j)) :=
        (tendsto_const_nhds.mul h1).sub tendsto_const_nhds
      have hden : Tendsto (fun k : ℕ => (Real.sqrt (‖x‖ ^ 2 + (ε k) ^ 2)) ^ 3)
          atTop (𝓝 (‖x‖ ^ 3)) := by
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg x)] using
          ((Real.continuous_sqrt.tendsto _).comp h1).pow 3
      have hh : Tendsto (fun k : ℕ => hEps (ε k) i j x) atTop (𝓝 (hess i j x)) := by
        rw [hess, if_neg hx_ne]
        exact hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx_ne))
      exact hh.mul tendsto_const_nhds
  simp_rw [h_eq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end OMA.P_mo_165744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  intro h_main
  have h_cd : ContDiffOn ℝ 1 (fun x : OMA.P_mo_165744.E2 => ‖x‖) Set.univ :=
    h_main 2 Set.univ (fun x => ‖x‖) isOpen_univ convex_univ convexOn_univ_norm fun i j =>
      ⟨OMA.P_mo_165744.hess i j, OMA.P_mo_165744.locallyIntegrableOn_hess i j,
        fun φ hφ hφ_cs _ => OMA.P_mo_165744.dist_hess_eq i j hφ hφ_cs⟩
  have h_diff : DifferentiableAt ℝ (fun x : OMA.P_mo_165744.E2 => ‖x‖) 0 :=
    h_cd.differentiableOn_one.differentiableAt Filter.univ_mem
  exact not_differentiableAt_norm_zero OMA.P_mo_165744.E2 h_diff

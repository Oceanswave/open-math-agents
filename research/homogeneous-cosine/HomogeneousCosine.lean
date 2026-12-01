import OMAStatements.S_mo_391045

open Real Set Filter MeasureTheory
open scoped Topology

namespace HomogeneousCosine

noncomputable def centered (h : ℝ → ℝ) (u t : ℝ) : ℝ :=
  h (cos (t+arccos u/2)) * h (cos (t-arccos u/2))

theorem center (h : ℝ → ℝ) (u : ℝ) :
    OMA.S_mo_391045.G h u = ∫ t in (0:ℝ)..2*π, centered h u t := by
  let a := arccos u
  let f := fun t : ℝ => h (cos t)*h (cos (t-a))
  have per : Function.Periodic f (2*π) := by
    intro t
    simp [f,show t+2*π-a=(t-a)+2*π by ring]
  have eq : centered h u = fun t => f (t+a/2) := by
    funext t
    simp only [centered,f,a]
    rw [show t+arccos u/2-arccos u=t-arccos u/2 by ring]
  rw [eq,intervalIntegral.integral_comp_add_right]
  simpa [OMA.S_mo_391045.G,f,a,add_comm] using per.intervalIntegral_add_eq 0 (a/2)

theorem euler {h : ℝ → ℝ} {p x : ℝ} (dh : DifferentiableAt ℝ h x)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x) :
    deriv h x * x = p*h x := by
  have dh' : HasDerivAt h (deriv h x) (1*x) := by simpa using dh.hasDerivAt
  have left := dh'.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const x)
  have right := (Real.hasDerivAt_rpow_const (x:=1) (p:=p) (Or.inl one_ne_zero)).mul_const (h x)
  have eq : (fun r : ℝ => r^p*h x) =ᶠ[𝓝 1] fun r => h (r*x) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with r hr using (hom r hr x).symm
  have right' := right.congr_of_eventuallyEq eq.symm
  simpa [Function.comp_def] using (show HasDerivAt (fun r : ℝ => h (r*x)) (deriv h x * x) 1 by
    simpa [Function.comp_def] using left).unique right'

theorem centered_derivative {h : ℝ → ℝ} {p u t : ℝ} (hp : 0<p)
    (hu : u∈Ioo (-1:ℝ) 1)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x)
    (hx : DifferentiableAt ℝ h (cos (t+arccos u/2)))
    (hy : DifferentiableAt ℝ h (cos (t-arccos u/2))) :
    HasDerivAt (fun v => centered h v t) (centered (deriv h) u t/(2*p)) u := by
  let x := fun v : ℝ => cos (t+arccos v/2)
  let y := fun v : ℝ => cos (t-arccos v/2)
  have da := (hasDerivAt_arccos hu.1.ne' hu.2.ne).div_const 2
  have dx : DifferentiableAt ℝ x u := ((da.const_add t).cos).differentiableAt
  have dy : DifferentiableAt ℝ y u := ((da.const_sub t).cos).differentiableAt
  have xy := dx.hasDerivAt.mul dy.hasDerivAt
  have expr : (fun v => (v+cos (2*t))/2) =ᶠ[𝓝 u] fun v => x v*y v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    have id := two_mul_cos_mul_cos (t+arccos v/2) (t-arccos v/2)
    rw [show t+arccos v/2-(t-arccos v/2)=arccos v by ring,
        show t+arccos v/2+(t-arccos v/2)=2*t by ring,cos_arccos hv.1.le hv.2.le] at id
    dsimp [x,y]; linarith
  have speed := xy.unique ((((hasDerivAt_id' u).add_const (cos (2*t))).div_const 2).congr_of_eventuallyEq expr.symm)
  have actual := (hx.hasDerivAt.comp u dx.hasDerivAt).mul (hy.hasDerivAt.comp u dy.hasDerivAt)
  apply actual.congr_deriv
  change _ = deriv h (x u) * deriv h (y u) / (2*p)
  rw [eq_div_iff (by positivity)]
  have ex := euler (x:=x u) hx hom
  have ey := euler (x:=y u) hy hom
  dsimp only [Function.comp_apply] at *
  linear_combination 2 * deriv h (x u) * deriv h (y u) * speed -
    2 * deriv h (x u) * deriv x u * ey - 2 * deriv h (y u) * deriv y u * ex

theorem homogeneous_regular {h : ℝ → ℝ} {p : ℝ} (hp : 1≤p)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x) :
    LocallyLipschitz h ∧ ∀ x ≠ 0, DifferentiableAt ℝ h x := by
  have pos : 0<p := by linarith
  have smoothPow : ContDiff ℝ 1 (fun x : ℝ => x ^ p) :=
    Real.contDiff_rpow_const_of_le (n:=1) (by simpa)
  have plus (x : ℝ) (hx : 0<x) : h x=x^p*h 1 := by simpa using hom x hx 1
  have minus (x : ℝ) (hx : x<0) : h x=(-x)^p*h (-1) := by simpa using hom (-x) (by linarith) (-1)
  have zero : h 0=0 := by
    have eq := hom 2 (by norm_num) 0
    simp only [mul_zero] at eq
    have coeff : 1<(2:ℝ)^p := Real.one_lt_rpow (by norm_num) pos
    exact (mul_eq_zero.mp (show ((2:ℝ)^p-1)*h 0=0 by linarith)).resolve_left (by linarith)
  have repr : h = fun x => (max x 0)^p*h 1+(max (-x) 0)^p*h (-1) := by
    funext x
    rcases lt_trichotomy x 0 with neg | rfl | positive
    · simp [max_eq_right neg.le,max_eq_left (neg_nonneg.mpr neg.le),Real.zero_rpow pos.ne',minus x neg]
    · simp [zero,Real.zero_rpow pos.ne']
    · simp [max_eq_left positive.le,max_eq_right (neg_nonpos.mpr positive.le),Real.zero_rpow pos.ne',
        plus x positive]
  constructor
  · rw [repr]
    have term (c : ℝ) : LocallyLipschitz (fun x : ℝ => x^p*c) :=
      (smoothPow.mul contDiff_const).locallyLipschitz
    exact ((term _).comp ((LocallyLipschitz.id (α:=ℝ)).max_const 0)).add
      ((term _).comp ((LocallyLipschitz.id (α:=ℝ)).neg.max_const 0))
  · intro x hx
    rcases lt_or_gt_of_ne hx with neg | positive
    · have eq : h =ᶠ[𝓝 x] fun v => (-v)^p*h (-1) :=
        by filter_upwards [Iio_mem_nhds neg] with v hv using minus v hv
      apply eq.differentiableAt_iff.mpr
      exact (((smoothPow.comp contDiff_neg).mul contDiff_const).differentiable (by norm_num)).differentiableAt
    · have eq : h =ᶠ[𝓝 x] fun v => v^p*h 1 :=
        by filter_upwards [Ioi_mem_nhds positive] with v hv using plus v hv
      exact eq.differentiableAt_iff.mpr ((smoothPow.mul contDiff_const).differentiable (by norm_num)).differentiableAt

private theorem almost_all_cos (b : ℝ) : ∀ᵐ t : ℝ, cos (t+b) ≠ 0 := by
  filter_upwards [ae_all_iff.mpr (fun k : ℤ => volume.ae_ne (((2*k+1:ℝ)*π/2)-b))] with t ht
  intro h
  obtain ⟨k,hk⟩ := cos_eq_zero_iff.mp h
  exact ht k (by linarith)

private theorem rectangle_lipschitz {h : ℝ → ℝ} (reg : LocallyLipschitz h) {u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) :
    ∃ (K : NNReal) (S : Set ℝ), S∈𝓝 u ∧ ∀ t∈Icc (0:ℝ) (2*π),
      LipschitzOnWith K (fun z => centered h z t) S := by
  let x := fun q : ℝ × ℝ => cos (q.2+q.1/2)
  let y := fun q : ℝ × ℝ => cos (q.2-q.1/2)
  let f := fun q : ℝ × ℝ => h (x q)*h (y q)
  have lx := reg.comp (show ContDiff ℝ 1 x by dsimp [x]; fun_prop).locallyLipschitz
  have ly := reg.comp (show ContDiff ℝ 1 y by dsimp [y]; fun_prop).locallyLipschitz
  have spec : LocallyLipschitz f :=
    (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1*q.2) by fun_prop).locallyLipschitz.comp (lx.prodMk ly)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc (a:=(0:ℝ)) (b:=π)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))) spec.locallyLipschitzOn
  obtain ⟨L,S,hs,hL⟩ := (contDiffAt_arccos (n:=1) hu.1.ne' hu.2.ne).exists_lipschitzOnWith
  refine ⟨C*L,S,hs,fun t ht => LipschitzOnWith.of_dist_le_mul (fun v hv w hw => ?_)⟩
  have hits (z : ℝ) : (arccos z,t) ∈ Icc (0:ℝ) π ×ˢ Icc (0:ℝ) (2*π) :=
    ⟨⟨arccos_nonneg _,arccos_le_pi _⟩,ht⟩
  have eq := hC.dist_le_mul (arccos v,t) (hits v) (arccos w,t) (hits w)
  rw [dist_prod_same_right] at eq
  exact eq.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hL.dist_le_mul v hv w hw) C.2)

theorem correlation {h : ℝ → ℝ} {p u : ℝ} (hp : 1≤p)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x) (hu : u∈Ioo (-1:ℝ) 1) :
    HasDerivAt (OMA.S_mo_391045.G h) (OMA.S_mo_391045.G (deriv h) u/(2*p)) u := by
  obtain ⟨reg,away⟩ := homogeneous_regular hp hom
  have hc := reg.continuous
  have row (z : ℝ) : Continuous (centered h z) := by unfold centered; fun_prop
  obtain ⟨K,S,hs,lip⟩ := rectangle_lipschitz reg hu
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ:=volume) (a:=0) (b:=2*π) (F:=centered h)
    (F':=fun t => centered (deriv h) u t/(2*p)) (bound:=fun _ => (K:ℝ)) hs
    (Filter.Eventually.of_forall fun z => (row z).aestronglyMeasurable) ((row u).intervalIntegrable _ _)
    (by apply Measurable.aestronglyMeasurable; unfold centered; fun_prop (disch := exact measurable_deriv h))
    (Filter.Eventually.of_forall fun t ht => by
      rw [uIoc_of_le (by positivity : 0≤2*π)] at ht
      simpa using lip t ⟨ht.1.le,ht.2⟩)
    intervalIntegrable_const (by
      filter_upwards [almost_all_cos (arccos u/2), almost_all_cos (-(arccos u/2))] with t hx hy _
      exact centered_derivative (by linarith) hu hom (away _ hx) (away _ (by simpa [sub_eq_add_neg] using hy)))).2
  simpa only [← center,intervalIntegral.integral_div] using key

private theorem continuous_correlation {f : ℝ → ℝ} (meas : Measurable f) {B : ℝ}
    (bounded : ∀ x ∈ Icc (-1:ℝ) 1, ‖f x‖ ≤ B) (away : ∀ x ≠ 0, ContinuousAt f x) :
    Continuous (OMA.S_mo_391045.G f) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  unfold OMA.S_mo_391045.G
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B*B)
  · filter_upwards with v
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with v
    filter_upwards with t _
    have bd (z : ℝ) := bounded (cos z) ⟨neg_one_le_cos z,cos_le_one z⟩
    rw [norm_mul]
    exact mul_le_mul (bd _) (bd _) (norm_nonneg _) ((norm_nonneg _).trans (bd t))
  · exact intervalIntegrable_const
  · filter_upwards [almost_all_cos (-(arccos u))] with t ht _
    exact continuousAt_const.mul ((away _ (by simpa [sub_eq_add_neg] using ht)).comp
      (by fun_prop : ContinuousAt (fun v => cos (t-arccos v)) u))

/-- The same identity using the derivative relative to the closed correlation interval. -/
theorem correlation_closed {h : ℝ → ℝ} {p : ℝ} (hp : 1≤p)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x) {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    HasDerivWithinAt (OMA.S_mo_391045.G h) (OMA.S_mo_391045.G (deriv h) u/(2*p)) (Icc (-1) 1) u := by
  obtain ⟨reg,away⟩ := homogeneous_regular hp hom
  obtain ⟨B,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn reg.continuous.continuousOn
  have gh := continuous_correlation reg.continuous.measurable bd (fun _ _ => reg.continuous.continuousAt)
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(-2:ℝ)) (b:=2)) reg.locallyLipschitzOn
  have bound (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : ‖deriv h x‖ ≤ K :=
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (by linarith [hx.1] : -2<x) (by linarith [hx.2] : x<2)) lip
  have dc (x : ℝ) (hx : x≠0) : ContinuousAt (deriv h) x := by
    have eq : deriv h =ᶠ[𝓝 x] fun y => p*h y/y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (eq_div_iff hy).mpr (euler (away y hy) hom)
    exact ((continuousAt_const.mul reg.continuous.continuousAt).div continuousAt_id hx).congr_of_eventuallyEq eq
  have dg := (continuous_correlation (measurable_deriv h) bound dc).div_const (2*p)
  have interior := fun v (hv : v∈Ioo (-1:ℝ) 1) => correlation hp hom hv
  have diff : DifferentiableOn ℝ (OMA.S_mo_391045.G h) (Ioo (-1) 1) :=
    fun v hv => (interior v hv).differentiableAt.differentiableWithinAt
  rcases hu.1.eq_or_lt with rfl | left
  · have nh := Ioo_mem_nhdsGT (by norm_num : (-1:ℝ)<1)
    apply (hasDerivWithinAt_Ici_of_tendsto_deriv diff gh.continuousAt.continuousWithinAt nh
      ((tendsto_inf_left (dg.continuousAt (x:=(-1:ℝ)))).congr' ?_)).mono Icc_subset_Ici_self
    filter_upwards [nh] with v hv using (interior v hv).deriv.symm
  rcases hu.2.eq_or_lt with rfl | right
  · have nh := Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<1)
    apply (hasDerivWithinAt_Iic_of_tendsto_deriv diff gh.continuousAt.continuousWithinAt nh
      ((tendsto_inf_left (dg.continuousAt (x:=(1:ℝ)))).congr' ?_)).mono Icc_subset_Iic_self
    filter_upwards [nh] with v hv using (interior v hv).deriv.symm
  exact (interior u ⟨left,right⟩).hasDerivWithinAt

/-- The derivative-factor correlation, including the one-sided endpoint values. -/
theorem derivative_factor {h : ℝ → ℝ} {p u : ℝ} (hp : 1≤p)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, h (r*x)=r^p*h x) (hu : u∈Icc (-1:ℝ) 1) :
    OMA.S_mo_391045.G (deriv h) u =
      2*p*derivWithin (OMA.S_mo_391045.G h) (Icc (-1) 1) u := by
  rw [(correlation_closed hp hom hu).derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) u hu)]
  field_simp [show p≠0 by linarith]

#print axioms derivative_factor
#print axioms correlation
#print axioms correlation_closed
end HomogeneousCosine

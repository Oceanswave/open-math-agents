import Mathlib

/-! Uniform estimates for the Plackett representation in MSS, Appendix B. -/
namespace FriendlyGaussian
open Set Filter MeasureTheory

noncomputable def slope (t b : ℝ) : ℝ :=
  Real.exp (-t^2 / b) / (2 * Real.pi * Real.sqrt (b*(1-b)))

noncomputable def logSlopeDeriv (t b : ℝ) : ℝ :=
  t^2 / b^2 + (2*b-1)/(2*b*(1-b))

private theorem box {b t : ℝ} (hb : 0.495 ≤ b) (hb' : b ≤ 0.505)
    (ht : -0.201581 ≤ t) (ht' : t ≤ -0.19158) :
    0.036 ≤ t^2 ∧ t^2 ≤ 0.041 ∧ 0.249975 ≤ b*(1-b) ∧ b*(1-b) ≤ 0.25 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ -t-0.19158) (by linarith : 0 ≤ -t+0.19158)]
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t+0.201581) (by linarith : 0 ≤ 0.201581-t)]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')]
  · nlinarith [sq_nonneg (b-1/2)]

/-- Claim B.20, with stronger bounds on both sides. -/
theorem slope_bounds {b t : ℝ} (hb : 0.495 ≤ b) (hb' : b ≤ 0.505)
    (ht : -0.201581 ≤ t) (ht' : t ≤ -0.19158) :
    0.290 ≤ slope t b ∧ slope t b ≤ 0.300 := by
  obtain ⟨htl,htu,hbl,hbu⟩ := box hb hb' ht ht'
  have bp : 0 < b := by linarith
  have br : 0 ≤ b*(1-b) := by linarith
  have sr := Real.sq_sqrt br
  have sr0 := Real.sqrt_nonneg (b*(1-b))
  have sl : 0.4999 ≤ Real.sqrt (b*(1-b)) := by nlinarith
  have su : Real.sqrt (b*(1-b)) ≤ 0.5 := by nlinarith
  have el : -(0.083 : ℝ) ≤ -t^2/b := (le_div_iff₀ bp).mpr (by nlinarith)
  have eu : (0.071 : ℝ) ≤ t^2/b := (le_div_iff₀ bp).mpr (by nlinarith)
  have exl := Real.add_one_le_exp (-t^2/b)
  have exu := Real.add_one_le_exp (t^2/b)
  have ex : Real.exp (-t^2/b) ≤ 0.934 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have dl : 2*3.14*0.4999 ≤ 2*Real.pi*Real.sqrt (b*(1-b)) := by
    gcongr
    exact Real.pi_gt_d2.le
  have du : 2*Real.pi*Real.sqrt (b*(1-b)) ≤ 2*3.15*0.5 := by
    gcongr
    exact Real.pi_lt_d2.le
  have dp : 0 < 2*Real.pi*Real.sqrt (b*(1-b)) := by linarith
  unfold slope
  exact ⟨(le_div_iff₀ dp).mpr (by linarith), (div_le_iff₀ dp).mpr (by linarith)⟩

/-- Claim B.21 follows from logarithmic differentiation of the slope. -/
theorem combined_bound {b t : ℝ} (hb : 0.495 ≤ b) (hb' : b ≤ 0.505)
    (ht : -0.201581 ≤ t) (ht' : t ≤ -0.19158) :
    b * (slope t b * logSlopeDeriv t b) + 2*slope t b ≤ 0.630 := by
  obtain ⟨htl,htu,hbl,hbu⟩ := box hb hb' ht ht'
  obtain ⟨sl,su⟩ := slope_bounds hb hb' ht ht'
  have b2 : 0.245 ≤ b^2 := by nlinarith [sq_nonneg (b-0.495)]
  have q1 : t^2/b^2 ≤ 0.168 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have q2 : (2*b-1)/(2*b*(1-b)) ≤ 0.021 :=
    (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
  have ld : logSlopeDeriv t b ≤ 0.189 := by unfold logSlopeDeriv; linarith
  calc
    _ ≤ (0.505 : ℝ) * (0.300 * 0.189) + 2*0.300 := by
      calc
        _ ≤ b * (slope t b * 0.189) + 2*slope t b := by gcongr
        _ ≤ _ := by gcongr
    _ ≤ _ := by norm_num

/-- The normal tail squared at correlation zero, plus the signed Plackett integral. -/
noncomputable def probability (t b : ℝ) : ℝ :=
  (1/2 + (∫ x in (0:ℝ)..(-t), Real.exp (-x^2)) / Real.sqrt Real.pi)^2 +
    ∫ x in (1/2:ℝ)..b, slope t x

/-- The correlation integral appearing before the squared univariate
Gaussian tail in MSS Claim B.6, written in their correlation variable. -/
noncomputable def correlationKernel (t x : ℝ) : ℝ :=
  Real.exp (-2*t^2/(1+x)) / (2*Real.pi*Real.sqrt (1-x^2))

theorem plackett_change_variables (t b : ℝ) :
    (∫ u in (1/2:ℝ)..b, slope t u) =
      ∫ x in (0:ℝ)..(2*b-1), correlationKernel t x := by
  have integrand (u : ℝ) : slope t u = 2 * correlationKernel t (2*u-1) := by
    have arg : -2*t^2/(1+(2*u-1)) = -t^2/u := by
      rw [show (1:ℝ)+(2*u-1) = 2*u by ring,show -2*t^2 = 2*(-t^2) by ring,
        mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    have sr : Real.sqrt (1-(2*u-1)^2) = 2*Real.sqrt (u*(1-u)) := by
      rw [show 1-(2*u-1)^2 = 4*(u*(1-u)) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    unfold slope correlationKernel
    rw [arg,sr]
    ring
  simp_rw [integrand,intervalIntegral.integral_const_mul]
  have change := intervalIntegral.smul_integral_comp_mul_sub
    (a := (1/2:ℝ)) (b := b) (correlationKernel t) 2 1
  simpa only [smul_eq_mul,show (2:ℝ)*(1/2)-1 = 0 by norm_num] using change

private theorem slope_cont {t b : ℝ} (h : 0 < b) (h' : b < 1) :
    ContinuousAt (slope t) b := by
  have hb : b ≠ 0 := ne_of_gt h
  have hs : Real.sqrt (b*(1-b)) ≠ 0 := by positivity
  unfold slope
  fun_prop (disch := aesop)

theorem probability_hasDerivAt {t b : ℝ} (h : 0 < b) (h' : b < 1) :
    HasDerivAt (probability t) (slope t b) b := by
  have sub : Set.uIcc (1/2:ℝ) b ⊆ Set.Ioo 0 1 :=
    (Set.ordConnected_Ioo.uIcc_subset (by constructor <;> norm_num) ⟨h,h'⟩)
  have cont : ContinuousOn (slope t) (Set.uIcc (1/2) b) :=
    fun x hx ↦ (slope_cont (sub hx).1 (sub hx).2).continuousWithinAt
  have loc : ContinuousOn (slope t) (Set.Ioo 0 1) :=
    fun x hx ↦ (slope_cont hx.1 hx.2).continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right cont.intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo loc b ⟨h,h'⟩) (slope_cont h h')
  unfold probability
  simpa using hd.const_add ((1/2 + (∫ x in (0:ℝ)..(-t), Real.exp (-x^2)) / Real.sqrt Real.pi)^2)

theorem slope_hasDerivAt {t b : ℝ} (h : 0 < b) (h' : b < 1) :
    HasDerivAt (slope t) (slope t b * logSlopeDeriv t b) b := by
  have hq : 0 < b*(1-b) := by positivity
  have hs : 0 < Real.sqrt (b*(1-b)) := Real.sqrt_pos.2 hq
  have hp := Real.pi_pos
  have id' := hasDerivAt_id b
  have num := (((hasDerivAt_const b (-t^2)).div id' h.ne').exp)
  have inner := id'.mul ((hasDerivAt_const b (1:ℝ)).sub id')
  have den := (inner.sqrt hq.ne').const_mul (2*Real.pi)
  have hd : HasDerivAt (slope t) _ b := num.div den (by dsimp; positivity)
  convert hd using 1
  unfold slope logSlopeDeriv
  dsimp
  field_simp
  ring_nf
  rw [Real.sq_sqrt (show 0 ≤ b-b^2 by nlinarith)]
  field_simp [ne_of_gt (sub_pos.mpr h')]

private theorem gaussian_int_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u-u^3/3 ≤ ∫ x in (0:ℝ)..u, Real.exp (-x^2) ∧
    (∫ x in (0:ℝ)..u, Real.exp (-x^2)) ≤ u-u^3/6 := by
  have hgc : Continuous (fun x : ℝ ↦ Real.exp (-x^2)) := by fun_prop
  have hc : Continuous (fun x : ℝ ↦ x^2) := by fun_prop
  have hc' : Continuous (fun x : ℝ ↦ x^2 / 2) := by fun_prop
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hu
    ((continuous_const.sub hc).intervalIntegrable 0 u) (hgc.intervalIntegrable 0 u)
    (fun x (_ : x ∈ Icc 0 u) ↦ (show 1-x^2 ≤ Real.exp (-x^2) by linarith [Real.add_one_le_exp (-x^2)]))
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hu (hgc.intervalIntegrable 0 u)
    ((continuous_const.sub hc').intervalIntegrable 0 u)
    (fun x (hx : x ∈ Icc 0 u) ↦ (show Real.exp (-x^2) ≤ 1-x^2/2 by
      have xx : x^2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (by linarith [hx.2] : 0 ≤ 1-x)]
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hn : 0 ≤ 1-x^2/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x^2)) hn,
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr xx)]))
  simp only [Pi.sub_apply] at h1 h2
  rw [intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow] at h1
  rw [intervalIntegral.integral_sub (by simp) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow] at h2
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Claim B.19. The proof uses elementary quadratic Gaussian envelopes,
the exact polynomial integrals and a uniform bound on the Plackett correction. -/
theorem probability_bounds {b t : ℝ} (hb : 0.495 ≤ b) (hb' : b ≤ 0.505)
    (ht : -0.201581 ≤ t) (ht' : t ≤ -0.19158) :
    0.36544 ≤ probability t b ∧ probability t b ≤ 0.37761 := by
  have hu : 0.19158 ≤ -t := by linarith
  have hu' : -t ≤ 0.201581 := by linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.19158) hu 3
  have hpow' := pow_le_pow_left₀ (by linarith : 0 ≤ -t) hu' 3
  obtain ⟨hlo,hhi⟩ := gaussian_int_bounds (show 0 ≤ -t by linarith) (show -t ≤ 1 by linarith)
  have sl : 1.772 ≤ Real.sqrt Real.pi := by nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_gt_d4]
  have su : Real.sqrt Real.pi ≤ 1.773 := by nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_lt_d4]
  let z := (∫ x in (0:ℝ)..(-t), Real.exp (-x^2)) / Real.sqrt Real.pi
  have zlo : 0.106 ≤ z := (le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)).mpr (by linarith)
  have zhi : z ≤ 0.11311 := (div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)).mpr (by linarith)
  have sub : uIcc (1/2:ℝ) b ⊆ Icc 0.495 0.505 :=
    ordConnected_Icc.uIcc_subset (by constructor <;> norm_num) ⟨hb,hb'⟩
  have corr := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1/2 : ℝ)) (b := b) (C := (0.300 : ℝ)) (f := slope t) (by
      intro x hx
      obtain ⟨l,r⟩ := sub (uIoc_subset_uIcc hx)
      obtain ⟨l',r'⟩ := slope_bounds l r ht ht'
      rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith)])
  rw [Real.norm_eq_abs] at corr
  have hbabs : |b-1/2| ≤ 0.005 := abs_le.mpr ⟨by linarith,by linarith⟩
  have c := abs_le.mp (corr.trans (mul_le_mul_of_nonneg_left hbabs (by norm_num)))
  change 0.36544 ≤ (1/2+z)^2 + _ ∧ (1/2+z)^2 + _ ≤ 0.37761
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2+0.106) (add_le_add_right zlo (1/2)) 2
  have r := pow_le_pow_left₀ (by linarith : 0 ≤ 1/2+z) (add_le_add_right zhi (1/2)) 2
  constructor <;> linarith [c.1,c.2]

/-- All three claims as inequalities about the value and actual derivatives
of the one-dimensional representation from Claim B.6. -/
theorem appendix_claims {b a : ℝ} (hb : 0.495 ≤ b) (hb' : b ≤ 0.505)
    (ha : -0.45 ≤ a) (ha' : a ≤ -0.44) :
    let f := probability (0.2484195 + a)
    (0.36544 ≤ f b ∧ f b ≤ 0.37761) ∧
    (0.278 ≤ deriv f b ∧ deriv f b ≤ 0.311) ∧
    b * deriv (deriv f) b + 2 * deriv f b ≤ 0.630 := by
  let t := 0.2484195+a
  have ht : -0.201581 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ -0.19158 := by dsimp [t]; linarith
  have bp : 0 < b := by linarith
  have bl : b < 1 := by linarith
  have hloc : deriv (probability t) =ᶠ[nhds b] slope t := by
    filter_upwards [Ioo_mem_nhds bp bl] with x hx
    exact (probability_hasDerivAt hx.1 hx.2).deriv
  have d := (probability_hasDerivAt (t := t) bp bl).deriv
  have dd := hloc.deriv_eq.trans (slope_hasDerivAt (t := t) bp bl).deriv
  obtain ⟨sl,su⟩ := slope_bounds hb hb' ht ht'
  change (_ ∧ _) ∧ (0.278 ≤ deriv (probability t) b ∧ _) ∧
    b * deriv (deriv (probability t)) b + 2 * deriv (probability t) b ≤ _
  refine ⟨probability_bounds hb hb' ht ht', ?_, ?_⟩
  · constructor <;> rw [d] <;> linarith
  · rw [dd, d]
    exact combined_bound hb hb' ht ht'

#print axioms appendix_claims
end FriendlyGaussian

import OMAStatements.S_arxiv_2111_02731

-- Reference: google-deepmind/formal-papers-2021 (arxiv/2111.02731)
-- Credit: @Oceanswave

/-!
# Disproof of the compound Poisson representation for conditional stable Poisson-Kingman laws

At index `α = 1 / 2` and sample size `n = 3`, the two-block EPPF coefficient of the negative
binomial compound Poisson sampling model satisfies
`cpWeight (1 / 2) 3 z 2 = 2 * z / (3 + 3 * z + z ^ 2) ≤ 31 / 100`
for every `z > 0` (indeed, its global maximum is `2 / (3 + 2 * sqrt 3) < 31 / 100`).
Consequently, for every probability measure `μ` supported on `(0, ∞)`,
`∫ z, cpWeight (1 / 2) 3 z 2 ∂μ ≤ 31 / 100`.

On the other hand, for the conditional `(1 / 2)`-stable Poisson-Kingman law at `γ = dirac (4 / 5)`,
the corresponding two-block weight evaluates to
`pkWeight (1 / 2) levyDensity (4 / 5) 3 2 = (4 / 5) * ((1 + (4 / 5) ^ 2) * J - 4 / 5)`
where `J = exp ((4 / 5) ^ 2 / 2) * (sqrt (π / 2) - ∫ v in (0 : ℝ)..(4 / 5), exp (-v ^ 2 / 2))`.
Elementary polynomial bounds yield `pkWeight (1 / 2) levyDensity (4 / 5) 3 2 > 31 / 100`,
refuting the claimed representation.
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped BigOperators Topology

namespace Arxiv211102731Disproof

open OMA.S_arxiv_2111_02731

private lemma factorialCoefficient_half_three_zero :
    factorialCoefficient (1 / 2) 3 0 = 0 := by
  simp [factorialCoefficient]

private lemma factorialCoefficient_half_three_one :
    factorialCoefficient (1 / 2) 3 1 = 3 / 8 := by
  simp [factorialCoefficient]
  norm_num

private lemma factorialCoefficient_half_three_two :
    factorialCoefficient (1 / 2) 3 2 = 3 / 8 := by
  simp [factorialCoefficient]
  norm_num

private lemma factorialCoefficient_half_three_three :
    factorialCoefficient (1 / 2) 3 3 = 1 / 8 := by
  simp [factorialCoefficient]
  norm_num

private lemma cpWeight_half_three_two_le {z : ℝ} (hz : 0 < z) :
    cpWeight (1 / 2) 3 z 2 ≤ 31 / 100 := by
  unfold cpWeight
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero,
    factorialCoefficient_half_three_zero, factorialCoefficient_half_three_one,
    factorialCoefficient_half_three_two, factorialCoefficient_half_three_three]
  have hden : 0 < 0 + 0 * z ^ 0 + 3 / 8 * z ^ 1 + 3 / 8 * z ^ 2 + 1 / 8 * z ^ 3 := by
    positivity
  rw [div_le_iff₀ hden]
  have hquad : 0 < 31 * z ^ 2 - 107 * z + 93 := by
    nlinarith [sq_nonneg (62 * z - 107)]
  have hmul : 0 < z * (31 * z ^ 2 - 107 * z + 93) := mul_pos hz hquad
  linarith

private lemma integral_cpWeight_half_three_two_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ᵐ z ∂μ, 0 < z) (hint : Integrable (fun z => cpWeight (1 / 2) 3 z 2) μ) :
    ∫ z, cpWeight (1 / 2) 3 z 2 ∂μ ≤ 31 / 100 := by
  calc ∫ z, cpWeight (1 / 2) 3 z 2 ∂μ
      ≤ ∫ _z, (31 / 100 : ℝ) ∂μ :=
        integral_mono_ae hint (integrable_const _)
          (hμ_pos.mono fun _ hz => cpWeight_half_three_two_le hz)
    _ = 31 / 100 := by simp

private lemma exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-1 + x + exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + x) x := by
      have ha : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      exact ha.fun_add hb
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
      simpa using (hasDerivAt_id x).fun_neg.exp
    simpa [g, sub_neg_eq_add] using h1.fun_sub h2
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun x => (hderiv x).differentiableAt)
    intro x
    rw [(hderiv x).deriv]
    linarith [add_one_le_exp (-x)]
  have h0 : g 0 ≤ g t := hmono ht
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma pkWeight_half_three_two_eq_integral {ell : ℝ} :
    pkWeight (1 / 2) levyDensity ell 3 2 =
      ell * ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-(u ^ 2 / 2 + ell * u)) := by
  unfold pkWeight hermite
  simp only [↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.succ_ne_zero, pow_one,
    Nat.factorial_two, Nat.cast_ofNat]
  have hpow : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [hpow]
  let φ : ℝ → ℝ := fun u => u ^ 2 / 2
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      positivity
    · intro hx
      refine ⟨sqrt (2 * x), sqrt_pos.mpr (by positivity), ?_⟩
      rw [sq_sqrt (by positivity)]
      ring
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only [φ] at heq
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by linarith
    nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂]
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ u (Ioi (0 : ℝ)) u := fun u _ => by
    have hd : HasDerivAt φ u u := by
      simpa [φ] using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
    exact hd.hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun x : ℝ => (exp (-x) * x ^ (1 / 2 : ℝ)) * exp (-(ell * sqrt (2 * x))))
  rw [hφ_img] at hchg
  rw [hchg]
  have hpull :
      2 * ell * ((2 : ℝ) ^ (1 / 2 : ℝ) / 2 *
        ∫ u in Ioi (0 : ℝ), |u| • ((exp (-(φ u)) * (φ u) ^ (1 / 2 : ℝ)) *
          exp (-(ell * sqrt (2 * φ u))))) =
      ell * ∫ u in Ioi (0 : ℝ),
        (2 : ℝ) ^ (1 / 2 : ℝ) * (|u| * ((exp (-(φ u)) * (φ u) ^ (1 / 2 : ℝ)) *
          exp (-(ell * sqrt (2 * φ u))))) := by
    simp only [smul_eq_mul]
    rw [integral_const_mul]
    ring
  rw [hpull]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu_pos : 0 < u := hu
  have hsqrt2_ne : sqrt 2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
  have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) = sqrt 2 := by rw [sqrt_eq_rpow]
  have h2 : (φ u) ^ (1 / 2 : ℝ) = u / sqrt 2 := by
    dsimp only [φ]
    rw [← sqrt_eq_rpow, sqrt_div (sq_nonneg u), sqrt_sq hu_pos.le]
  have h3 : sqrt (2 * φ u) = u := by
    dsimp only [φ]
    have h2u : 2 * (u ^ 2 / 2) = u ^ 2 := by ring
    rw [h2u, sqrt_sq hu_pos.le]
  rw [abs_of_pos hu_pos, h1, h2, h3]
  dsimp only [φ]
  have hexp : exp (-(u ^ 2 / 2)) * exp (-(ell * u)) = exp (-(u ^ 2 / 2 + ell * u)) := by
    rw [← exp_add]
    congr 1
    ring
  calc sqrt 2 * (u * (exp (-(u ^ 2 / 2)) * (u / sqrt 2) * exp (-(ell * u))))
      = (sqrt 2 / sqrt 2) * u ^ 2 * (exp (-(u ^ 2 / 2)) * exp (-(ell * u))) := by ring
    _ = u ^ 2 * exp (-(u ^ 2 / 2 + ell * u)) := by rw [div_self hsqrt2_ne, one_mul, hexp]

private lemma integrableOn_exp_neg_quad {ell : ℝ} (hell : 0 ≤ ell) :
    IntegrableOn (fun u : ℝ => exp (-(u ^ 2 / 2 + ell * u))) (Ioi (0 : ℝ)) volume := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  nlinarith

private lemma integrableOn_sq_mul_exp_neg_quad {ell : ℝ} (hell : 0 ≤ ell) :
    IntegrableOn (fun u : ℝ => u ^ 2 * exp (-(u ^ 2 / 2 + ell * u))) (Ioi (0 : ℝ)) volume := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).integrableOn.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (exp_pos _).le)]
  have h1 : u ^ 2 ≤ 4 * exp (u ^ 2 / 4) := by
    linarith [add_one_le_exp (u ^ 2 / 4)]
  have h2 : exp (-(u ^ 2 / 2 + ell * u)) ≤ exp (-(u ^ 2 / 2)) :=
    exp_le_exp.mpr (by nlinarith)
  calc u ^ 2 * exp (-(u ^ 2 / 2 + ell * u))
      ≤ (4 * exp (u ^ 2 / 4)) * exp (-(u ^ 2 / 2)) :=
        mul_le_mul h1 h2 (exp_pos _).le (by positivity)
    _ = 4 * exp (-(1 / 4) * u ^ 2) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

private lemma integral_sq_mul_exp_neg_quad {ell : ℝ} (hell : 0 < ell) :
    (∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-(u ^ 2 / 2 + ell * u))) =
      (1 + ell ^ 2) * (∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2 + ell * u))) - ell := by
  let F : ℝ → ℝ := fun u => (ell - u) * exp (-(u ^ 2 / 2 + ell * u))
  let f' : ℝ → ℝ := fun u => (u ^ 2 - (1 + ell ^ 2)) * exp (-(u ^ 2 / 2 + ell * u))
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by
    exact (by fun_prop : Continuous F).continuousWithinAt
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f' u) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => ell - t) (-1) u := by
      simpa using (hasDerivAt_const u ell).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2 + ell * t)) (-(u + ell)) u := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => ell * t) ell u := by
        simpa using (hasDerivAt_id u).const_mul ell
      exact (ha.fun_add hb).fun_neg
    have hmul : HasDerivAt F ((-1) * exp (-(u ^ 2 / 2 + ell * u)) +
        (ell - u) * (exp (-(u ^ 2 / 2 + ell * u)) * (-(u + ell)))) u :=
      h1.fun_mul h2.exp
    convert hmul using 1
    dsimp only [f']
    ring
  have hint_sq : IntegrableOn (fun u : ℝ => u ^ 2 * exp (-(u ^ 2 / 2 + ell * u)))
      (Ioi (0 : ℝ)) volume := integrableOn_sq_mul_exp_neg_quad hell.le
  have hint_0 : IntegrableOn (fun u : ℝ => exp (-(u ^ 2 / 2 + ell * u)))
      (Ioi (0 : ℝ)) volume := integrableOn_exp_neg_quad hell.le
  have hint_f' : IntegrableOn f' (Ioi (0 : ℝ)) volume := by
    have heq : f' = fun u => u ^ 2 * exp (-(u ^ 2 / 2 + ell * u)) -
        (1 + ell ^ 2) * exp (-(u ^ 2 / 2 + ell * u)) := by
      ext u; dsimp only [f']; ring
    rw [heq]
    exact hint_sq.sub (hint_0.const_mul _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ => 2 / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (max 1 ell)] with u hu
    have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have huell : ell ≤ u := le_trans (le_max_right _ _) hu
    have hu_pos : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have habs : |ell - u| ≤ u := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hexp_le : exp (-(u ^ 2 / 2 + ell * u)) ≤ 2 / u ^ 2 := by
      have hpos : 0 < u ^ 2 / 2 := by positivity
      have hlb : u ^ 2 / 2 ≤ exp (u ^ 2 / 2 + ell * u) := by
        linarith [add_one_le_exp (u ^ 2 / 2 + ell * u), mul_nonneg hell.le hu_pos.le]
      rw [exp_neg, le_div_iff₀ (sq_pos_of_pos hu_pos)]
      have hinv := inv_anti₀ hpos hlb
      calc (exp (u ^ 2 / 2 + ell * u))⁻¹ * u ^ 2
          ≤ (u ^ 2 / 2)⁻¹ * u ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg u)
        _ = 2 := by field_simp [hu_pos.ne']
    calc |ell - u| * exp (-(u ^ 2 / 2 + ell * u))
        ≤ u * (2 / u ^ 2) := mul_le_mul habs hexp_le (exp_pos _).le hu_pos.le
      _ = 2 / u := by field_simp [hu_pos.ne']
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_f' htend
  have hF0 : F 0 = ell := by simp [F]
  rw [hF0, zero_sub] at hftc
  have hsplit : (∫ u in Ioi (0 : ℝ), f' u) =
      (∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-(u ^ 2 / 2 + ell * u))) -
        (1 + ell ^ 2) * (∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2 + ell * u))) := by
    have heq : f' = fun u => u ^ 2 * exp (-(u ^ 2 / 2 + ell * u)) -
        (1 + ell ^ 2) * exp (-(u ^ 2 / 2 + ell * u)) := by
      ext u; dsimp only [f']; ring
    rw [heq, integral_sub hint_sq (hint_0.const_mul _), integral_const_mul]
  linarith

private lemma integral_exp_neg_quad_eq {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2 + ell * u))) =
      exp (ell ^ 2 / 2) * (sqrt (π / 2) - ∫ v in (0 : ℝ)..ell, exp (-(1 / 2) * v ^ 2)) := by
  have hsq : ∀ u : ℝ, exp (-(u ^ 2 / 2 + ell * u)) =
      exp (ell ^ 2 / 2) * exp (-(1 / 2) * (u + ell) ^ 2) := fun u => by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [hsq]
  rw [integral_const_mul]
  congr 1
  have hshift : (∫ u in Ioi (0 : ℝ), exp (-(1 / 2) * (u + ell) ^ 2)) =
      ∫ v in Ioi ell, exp (-(1 / 2) * v ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hfun : (Ioi (0 : ℝ)).indicator (fun u : ℝ => exp (-(1 / 2) * (u + ell) ^ 2)) =
        fun u : ℝ => (Ioi ell).indicator (fun v : ℝ => exp (-(1 / 2) * v ^ 2)) (u + ell) := by
      ext u
      by_cases hu : 0 < u
      · have hue : ell < u + ell := by linarith
        simp [hu, hue]
      · have hue : ¬ ell < u + ell := by linarith
        simp [hu, hue]
    rw [hfun]
    exact integral_add_right_eq_self
      ((Ioi ell).indicator (fun v : ℝ => exp (-(1 / 2) * v ^ 2))) ell
  rw [hshift]
  have hint_all : Integrable (fun v : ℝ => exp (-(1 / 2) * v ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) ell ∪ Ioi ell := (Ioc_union_Ioi_eq_Ioi hell).symm
  have htot : (∫ v in Ioi (0 : ℝ), exp (-(1 / 2) * v ^ 2)) =
      (∫ v in Ioc (0 : ℝ) ell, exp (-(1 / 2) * v ^ 2)) +
        (∫ v in Ioi ell, exp (-(1 / 2) * v ^ 2)) := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn]
  have hgauss : (∫ v in Ioi (0 : ℝ), exp (-(1 / 2) * v ^ 2)) = sqrt (π / 2) := by
    rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
    have hdiv : π / (1 / 2 : ℝ) = 2 * π := by ring
    rw [hdiv]
    have h2 : sqrt (2 * π) / 2 = sqrt (π / 2) := by
      have hlhs : 0 ≤ sqrt (2 * π) / 2 := by positivity
      have hrhs : 0 ≤ sqrt (π / 2) := sqrt_nonneg _
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 * π by positivity),
        sq_sqrt (show (0 : ℝ) ≤ π / 2 by positivity),
        sq_nonneg (sqrt (2 * π) / 2 - sqrt (π / 2))]
    exact h2
  have hint_Ioc : (∫ v in Ioc (0 : ℝ) ell, exp (-(1 / 2) * v ^ 2)) =
      ∫ v in (0 : ℝ)..ell, exp (-(1 / 2) * v ^ 2) :=
    (intervalIntegral.integral_of_le hell).symm
  linarith

private lemma intervalIntegral_exp_neg_half_sq_le {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ v in (0 : ℝ)..ell, exp (-(1 / 2) * v ^ 2)) ≤ ell - ell ^ 3 / 6 + ell ^ 5 / 40 := by
  have hpoly : (∫ v in (0 : ℝ)..ell, (1 - v ^ 2 / 2 + v ^ 4 / 8)) =
      ell - ell ^ 3 / 6 + ell ^ 5 / 40 := by
    let H : ℝ → ℝ := fun v => v - v ^ 3 / 6 + v ^ 5 / 40
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) ell, HasDerivAt H (1 - v ^ 2 / 2 + v ^ 4 / 8) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (v ^ 2 / 2) v :=
        ((hasDerivAt_pow 3 v).div_const (6 : ℝ)).congr_deriv (by norm_num; ring)
      have h3 : HasDerivAt (fun x : ℝ => x ^ 5 / 40) (v ^ 4 / 8) v :=
        ((hasDerivAt_pow 5 v).div_const (40 : ℝ)).congr_deriv (by norm_num; ring)
      exact (h1.fun_sub h2).fun_add h3
    have hint : IntervalIntegrable (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 8) volume 0 ell :=
      (by fun_prop : Continuous fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 8).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [H]
    ring
  rw [← hpoly]
  refine intervalIntegral.integral_mono_on hell
    ((by fun_prop : Continuous fun v : ℝ => exp (-(1 / 2) * v ^ 2)).intervalIntegrable 0 ell)
    ((by fun_prop : Continuous fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 8).intervalIntegrable 0 ell) ?_
  intro v _
  have h := exp_neg_le_quadratic (t := v ^ 2 / 2) (by positivity)
  have heq1 : -(1 / 2 : ℝ) * v ^ 2 = -(v ^ 2 / 2) := by ring
  have heq2 : 1 - v ^ 2 / 2 + (v ^ 2 / 2) ^ 2 / 2 = 1 - v ^ 2 / 2 + v ^ 4 / 8 := by ring
  rw [heq1, ← heq2]
  exact h

private lemma pkWeight_half_four_fifths_gt :
    31 / 100 < pkWeight (1 / 2) levyDensity (4 / 5) 3 2 := by
  have hell_pos : (0 : ℝ) < 4 / 5 := by norm_num
  rw [pkWeight_half_three_two_eq_integral, integral_sq_mul_exp_neg_quad hell_pos,
    integral_exp_neg_quad_eq hell_pos.le]
  have hpi : (1252 / 1000 : ℝ) < sqrt (π / 2) := by
    have hpi2 : (3.14 : ℝ) < π := pi_gt_d2
    rw [lt_sqrt (by norm_num)]
    linarith
  have hint_ub : (∫ v in (0 : ℝ)..(4 / 5 : ℝ), exp (-(1 / 2) * v ^ 2)) ≤
      (4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 3 / 6 + (4 / 5 : ℝ) ^ 5 / 40 :=
    intervalIntegral_exp_neg_half_sq_le hell_pos.le
  have hexp_lb : 1 + ((4 / 5 : ℝ) ^ 2 / 2) + ((4 / 5 : ℝ) ^ 2 / 2) ^ 2 / 2 ≤
      exp ((4 / 5 : ℝ) ^ 2 / 2) := by
    have hsum := sum_le_exp_of_nonneg (x := (4 / 5 : ℝ) ^ 2 / 2) (by norm_num) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hsum
    norm_num at hsum ⊢
    linarith
  have hdiff_pos : 0 < (1252 / 1000 : ℝ) -
      ((4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 3 / 6 + (4 / 5 : ℝ) ^ 5 / 40) := by norm_num
  have hJ_lb : (1 + ((4 / 5 : ℝ) ^ 2 / 2) + ((4 / 5 : ℝ) ^ 2 / 2) ^ 2 / 2) *
      ((1252 / 1000 : ℝ) - ((4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 3 / 6 + (4 / 5 : ℝ) ^ 5 / 40)) <
      exp ((4 / 5 : ℝ) ^ 2 / 2) *
        (sqrt (π / 2) - ∫ v in (0 : ℝ)..(4 / 5 : ℝ), exp (-(1 / 2) * v ^ 2)) := by
    refine mul_lt_mul' hexp_lb (by linarith) hdiff_pos.le (exp_pos _)
  nlinarith

end Arxiv211102731Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_02731.main) := by
  intro hmain
  have hrep := hmain (1 / 2) OMA.S_arxiv_2111_02731.levyDensity
    (by norm_num) (by norm_num) (by simp [OMA.S_arxiv_2111_02731.StableDensity])
    (Measure.dirac (4 / 5 : ℝ)) inferInstance
    (by rw [ae_dirac_iff measurableSet_Ioi]; norm_num)
    3 (by omega)
  rcases hrep with ⟨μ, hμ_prob, hμ_pos, _, hweights⟩
  obtain ⟨hint, heq⟩ := hweights 2 (by omega) (by omega)
  have hdirac :
      (∫ ell, OMA.S_arxiv_2111_02731.pkWeight (1 / 2) OMA.S_arxiv_2111_02731.levyDensity ell 3 2
        ∂Measure.dirac (4 / 5 : ℝ)) =
      OMA.S_arxiv_2111_02731.pkWeight (1 / 2) OMA.S_arxiv_2111_02731.levyDensity (4 / 5) 3 2 := by
    rw [integral_dirac]
  have hub := Arxiv211102731Disproof.integral_cpWeight_half_three_two_le μ hμ_pos hint
  have hlb := Arxiv211102731Disproof.pkWeight_half_four_fifths_gt
  linarith

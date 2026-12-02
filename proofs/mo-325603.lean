import OMAStatements.S_mo_325603
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-325603`: every local correlation matrix lies in the convex hull of sign
outer products by expanding each bounded random variable `X i ω, Y j ω ∈ [-1, 1]` via independent
Bernoulli product weights and integrating against `μ`; conversely, any finite convex combination of
sign outer products is realized as expectations over a discrete probability measure on its index
type. -/

open OMA.S_mo_325603 MeasureTheory

private lemma wt_nonneg {α : Type} [Fintype α] (x : α → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (a : α → Bool) : 0 ≤ ∏ i : α, (1 + signValue (a i) * x i) / 2 := by
  refine Finset.prod_nonneg fun i _ => ?_
  have h := abs_le.mp (hx i)
  cases a i <;> simp [signValue] <;> linarith [h.1, h.2]

private lemma wt_le_one {α : Type} [Fintype α] (x : α → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (a : α → Bool) : ∏ i : α, (1 + signValue (a i) * x i) / 2 ≤ 1 := by
  refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
  · have h := abs_le.mp (hx i)
    cases a i <;> simp [signValue] <;> linarith [h.1, h.2]
  · have h := abs_le.mp (hx i)
    cases a i <;> simp [signValue] <;> linarith [h.1, h.2]

private lemma wt_sum {α : Type} [Fintype α] [DecidableEq α] (x : α → ℝ) :
    ∑ a : α → Bool, ∏ i : α, (1 + signValue (a i) * x i) / 2 = 1 := by
  rw [← Fintype.prod_sum (fun i b => (1 + signValue b * x i) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [signValue]
  ring

private lemma wt_expect {α : Type} [Fintype α] [DecidableEq α] (x : α → ℝ) (i₀ : α) :
    ∑ a : α → Bool, (∏ i : α, (1 + signValue (a i) * x i) / 2) * signValue (a i₀) = x i₀ := by
  have hterm : ∀ a : α → Bool,
      (∏ i : α, (1 + signValue (a i) * x i) / 2) * signValue (a i₀) =
      ∏ i : α, (if i = i₀ then ((1 + signValue (a i) * x i) / 2) * signValue (a i)
        else (1 + signValue (a i) * x i) / 2) := fun a => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 + signValue (a i) * x i) / 2)
      (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = i₀ then ((1 + signValue (a i) * x i) / 2) * signValue (a i)
        else (1 + signValue (a i) * x i) / 2) (Finset.mem_univ i₀), if_pos rfl]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, (1 + signValue (a i) * x i) / 2 =
        ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then ((1 + signValue (a i) * x i) / 2) * signValue (a i)
            else (1 + signValue (a i) * x i) / 2) :=
      Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b => if i = i₀ then ((1 + signValue b * x i) / 2) * signValue b
    else (1 + signValue b * x i) / 2)]
  rw [Finset.prod_eq_single i₀]
  · simp only [↓reduceIte]
    rw [Fintype.sum_bool]
    simp [signValue]
    ring
  · intro i _ hi
    simp only [if_neg hi]
    rw [Fintype.sum_bool]
    simp [signValue]
    ring
  · intro h
    exact absurd (Finset.mem_univ i₀) h

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  classical
  constructor
  · rintro ⟨Ω, m, μ, hprob, X, Y, hXm, hYm, hXb, hYb, hC⟩
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hprob
    let g : (ι → Bool) × (κ → Bool) → Ω → ℝ := fun ab ω =>
      (∏ i : ι, (1 + signValue (ab.1 i) * X i ω) / 2) *
      (∏ j : κ, (1 + signValue (ab.2 j) * Y j ω) / 2)
    have hg_nonneg : ∀ ab ω, 0 ≤ g ab ω := fun ab ω =>
      mul_nonneg (wt_nonneg (fun i => X i ω) (fun i => hXb i ω) ab.1)
        (wt_nonneg (fun j => Y j ω) (fun j => hYb j ω) ab.2)
    have hg_le_one : ∀ ab ω, g ab ω ≤ 1 := fun ab ω => by
      have ha := wt_le_one (fun i => X i ω) (fun i => hXb i ω) ab.1
      have hb0 := wt_nonneg (fun j => Y j ω) (fun j => hYb j ω) ab.2
      have hb := wt_le_one (fun j => Y j ω) (fun j => hYb j ω) ab.2
      calc g ab ω
          ≤ 1 * ∏ j : κ, (1 + signValue (ab.2 j) * Y j ω) / 2 :=
            mul_le_mul_of_nonneg_right ha hb0
        _ ≤ 1 := by linarith
    have hg_meas : ∀ ab, Measurable (g ab) := fun ab =>
      (Finset.measurable_prod Finset.univ fun i _ =>
        (measurable_const.add (measurable_const.mul (hXm i))).div measurable_const).mul
      (Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_const.add (measurable_const.mul (hYm j))).div measurable_const)
    have hg_int : ∀ ab, Integrable (g ab) μ := fun ab =>
      Integrable.of_bound (hg_meas ab).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ab ω)]
        exact hg_le_one ab ω)
    have hg_sum : ∀ ω, ∑ ab : (ι → Bool) × (κ → Bool), g ab ω = 1 := fun ω => by
      dsimp only [g]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [wt_sum, wt_sum, mul_one]
    have hg_expect : ∀ i j ω,
        ∑ ab : (ι → Bool) × (κ → Bool),
          g ab ω * (signValue (ab.1 i) * signValue (ab.2 j)) = X i ω * Y j ω := fun i j ω => by
      have hfac : ∀ ab : (ι → Bool) × (κ → Bool),
          g ab ω * (signValue (ab.1 i) * signValue (ab.2 j)) =
          ((∏ i' : ι, (1 + signValue (ab.1 i') * X i' ω) / 2) * signValue (ab.1 i)) *
          ((∏ j' : κ, (1 + signValue (ab.2 j') * Y j' ω) / 2) * signValue (ab.2 j)) := fun ab => by
        dsimp only [g]; ring
      simp_rw [hfac]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [wt_expect, wt_expect]
    let w : (ι → Bool) × (κ → Bool) → ℝ := fun ab => ∫ ω, g ab ω ∂μ
    have hw0 : ∀ ab, 0 ≤ w ab := fun ab => integral_nonneg (hg_nonneg ab)
    have hw1 : ∑ ab, w ab = 1 := by
      dsimp only [w]
      rw [← integral_finsetSum Finset.univ (fun ab _ => hg_int ab)]
      simp_rw [hg_sum]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine mem_convexHull_of_exists_fintype w
      (fun ab ij => signValue (ab.1 ij.1) * signValue (ab.2 ij.2))
      hw0 hw1 (fun ab => ⟨ab, rfl⟩) ?_
    funext p
    rcases p with ⟨i, j⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum Finset.univ (fun ab _ => (hg_int ab).mul_const _)]
    simp_rw [hg_expect i j]
    exact (hC i j).symm
  · intro hC
    obtain ⟨Ω, hfin, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hC
    let : Fintype Ω := hfin
    choose ab hab using hz
    let : MeasurableSpace Ω := ⊤
    let : DiscreteMeasurableSpace Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let μ : Measure Ω := ∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω
    have hprob : IsProbabilityMeasure μ := ⟨by
      change (∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω) Set.univ = 1
      rw [Measure.finsetSum_apply]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw0 ω), hw1, ENNReal.ofReal_one]⟩
    let X : ι → Ω → ℝ := fun i ω => signValue ((ab ω).1 i)
    let Y : κ → Ω → ℝ := fun j ω => signValue ((ab ω).2 j)
    refine ⟨Ω, ⊤, μ, hprob, X, Y, fun _ => Measurable.of_discrete, fun _ => Measurable.of_discrete, ?_, ?_, ?_⟩
    · intro i ω
      dsimp only [X]
      cases (ab ω).1 i <;> simp [signValue]
    · intro j ω
      dsimp only [Y]
      cases (ab ω).2 j <;> simp [signValue]
    · intro i j
      have hint : ∀ ω' : Ω, Integrable (fun ω => X i ω * Y j ω)
          (ENNReal.ofReal (w ω') • Measure.dirac ω') := fun ω' =>
        (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      dsimp only [μ]
      rw [integral_finsetSum_measure (fun ω' _ => hint ω')]
      have hterm : ∀ ω' : Ω,
          ∫ ω, X i ω * Y j ω ∂(ENNReal.ofReal (w ω') • Measure.dirac ω') =
          w ω' * z ω' (i, j) := fun ω' => by
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw0 ω')]
        have hval := congr_fun (hab ω') (i, j)
        exact congr_arg (w ω' * ·) hval
      simp_rw [hterm]
      have hCij := congr_fun hsum.symm (i, j)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hCij

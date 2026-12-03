import OMAStatements.S_mo_162758
import Mathlib

namespace OMA.R_mo_162758_R1
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

private theorem transfer_small_events {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (h0 : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
  have finite : ∫⁻ x, ν.rnDeriv μ x ∂μ ≠ ∞ :=
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)).ne
  have hi := tendsto_setLIntegral_zero (s := A) finite h0
  convert hi using 1
  funext n
  rw [← withDensity_apply _ (hA n), Measure.withDensity_rnDeriv_eq ν μ h]

private theorem incompatible_marginals {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A B : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (ha : Tendsto (fun n => μ (A n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => μ (B n)ᶜ) atTop (𝓝 0))
    (heq : ∀ n, ν (A n) = ν (B n)) : ¬ ν ≪ μ := by
  intro h
  have e := (transfer_small_events μ ν h A hA ha).add
    (transfer_small_events μ ν h (fun n => (B n)ᶜ) (fun n => (hB n).compl) hb)
  have one (n : ℕ) : ν (A n) + ν (B n)ᶜ = 1 := by
    rw [heq, measure_add_measure_compl (hB n), measure_univ]
  simp only [one, add_zero] at e
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)


section Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem projection_law (μ : Measure E) [IsGaussian μ] (hm : ∫ x, x ∂μ = 0)
    (u : E) :
    μ.map (fun x => inner ℝ u x) =
      gaussianReal 0 (inner ℝ (covarianceOperator μ u) u).toNNReal := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have m : ∫ x, L x ∂μ = 0 := by rw [IsGaussian.integral_dual (μ := μ) L, hm, map_zero]
  have v : variance L μ = inner ℝ (covarianceOperator μ u) u := by
    rw [variance_eq_integral (by fun_prop), m, covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ))]
    simp [L, pow_two]
  exact (IsGaussian.map_eq_gaussianReal (μ := μ) L).trans (by rw [m,v])

private theorem equal_rotated_projections (ν : Measure E) [IsGaussian ν]
    (hm : ∫ x, x ∂ν = 0) (u v : E) (t p q : ℝ)
    (hu : covarianceOperator ν u = p • u) (hv : covarianceOperator ν v = q • v)
    (orth : inner ℝ u v = 0) :
    ν.map (fun x => inner ℝ (t • (u + v)) x) =
      ν.map (fun x => inner ℝ (t • (u - v)) x) := by
  rw [projection_law ν hm, projection_law ν hm]
  have rev : inner ℝ v u = 0 := (real_inner_comm u v).trans orth
  simp [map_add, map_sub, hu, hv, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, orth, rev, mul_add]


private theorem rotated_test (ν : Measure E) [IsGaussian ν]
    (hm : ∫ x, x ∂ν = 0) (b : HilbertBasis (ℕ × Bool) ℝ E) (v : ℕ × Bool → ℝ)
    (hv : ∀ i, covarianceOperator ν (b i) = v i • b i)
    (σ : Equiv.Perm (ℕ × Bool)) (R : E ≃ₗᵢ[ℝ] E) (hR : ∀ i, R (b i) = b (σ i))
    (n : ℕ) (t δ : ℝ) (e f : E)
    (he : e = t • (b (n,false) + b (n,true)))
    (hf : f = t • (b (n,false) - b (n,true))) :
    ν.map R.symm {x | |inner ℝ e x| ≤ δ} = ν.map R.symm {x | |inner ℝ f x| ≤ δ} := by
  let S := {r : ℝ | |r| ≤ δ}
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have eval (u : E) : ν.map R.symm {x | |inner ℝ u x| ≤ δ} =
      ν.map (fun x => inner ℝ (R u) x) S := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const),
      Measure.map_apply (by fun_prop) ms]
    congr 1
    ext x
    simp [S, R.inner_map_eq_flip]
  rw [eval, eval]
  have hne : σ (n,false) ≠ σ (n,true) := σ.injective.ne (by simp)
  have eqm := equal_rotated_projections ν hm _ _ t _ _ (hv (σ (n,false)))
    (hv (σ (n,true))) (b.orthonormal.inner_eq_zero hne)
  rw [he, hf]
  simpa only [map_smul, map_add, map_sub, hR] using congrArg (fun ρ : Measure ℝ => ρ S) eqm

end Gaussian

/-- Realize a centered Gaussian with the indicated paired variances in a Hilbert basis.
The two limits give the one-dimensional Gaussian small-ball and tail estimates. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : HilbertBasis (ℕ × Bool) ℝ E), ∃ μ : Measure E,
    OMA.S_mo_162758.CenteredNondegenerate μ ∧
    (∀ i : ℕ × Bool, covarianceOperator μ (a i) =
      ((1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)) • a i) ∧
    Tendsto (fun n : ℕ => μ {x | |inner ℝ (a (n,false)) x| ≤ (1/2:ℝ)^(2*n)}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => μ {x | |inner ℝ (a (n,true)) x| ≤ (1/2:ℝ)^(2*n)}ᶜ) atTop (𝓝 0)

/-- Orthogonally rotate a Hilbert basis in disjoint two-dimensional planes.
The rotated basis vectors lie in the range of the positive diagonal square root. -/
def H2 : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (_ : TopologicalSpace.SeparableSpace E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (a b : HilbertBasis (ℕ × Bool) ℝ E) (Q : E →L[ℝ] E),
    Q.IsPositive ∧
    (∀ i : ℕ × Bool, Q.comp Q (a i) = ((1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)) • a i) ∧
    (∀ i, b i ∈ Set.range Q) ∧
    ∀ n : ℕ, a (n,false) = (Real.sqrt 2)⁻¹ • (b (n,false) + b (n,true)) ∧
      a (n,true) = (Real.sqrt 2)⁻¹ • (b (n,false) - b (n,true))

theorem main : H1 → H2 → type_of% @OMA.S_mo_162758.main := by
  intro realize geom
  obtain ⟨E, _, _, _, _, _, _, a, b, Q, pos, sq, rangeQ, rotate⟩ := geom
  obtain ⟨μ, hμ, diagμ, small, large⟩ := realize E a
  obtain ⟨ν, hν, diagν, _, _⟩ := realize E b
  let : IsGaussian μ := hμ.1
  let : IsGaussian ν := hν.1
  let v (i : ℕ × Bool) := (1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, ν, ℕ × Bool, a, b, v, Q, hμ, hν, pos, ?_, diagμ, diagν, rangeQ, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have ha := (a.hasSum_repr x).mapL (Q.comp Q)
    have hb := (a.hasSum_repr x).mapL (covarianceOperator μ)
    simp only [map_smul, sq, diagμ] at ha hb
    exact ha.unique hb
  · rintro ⟨σ,R,hR,ac⟩
    let ρ := ν.map R.symm
    let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (by fun_prop)
    exact incompatible_marginals μ ρ _ _ (fun n => measurableSet_le (by fun_prop) (by fun_prop))
      (fun n => measurableSet_le (by fun_prop) (by fun_prop)) small large
      (fun n => rotated_test ν hν.2.1 b v diagν σ R hR n _ _ _ _ (rotate n).1 (rotate n).2) ac

end OMA.R_mo_162758_R1

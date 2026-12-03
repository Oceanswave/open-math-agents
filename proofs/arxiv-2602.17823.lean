import OMAStatements.S_arxiv_2602_17823
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2602.17823`: The gradient constraint bounds the cost-adjusted gain from a jump

Consider `g q = h (x + q • κ) - q * c κ` along the segment `q ∈ [0, r]`. By the chain rule,
`HasDerivAt g (D (x + q • κ) κ - c κ) q` for every `q : ℝ`. Since `D` is continuous, the
integrand `q ↦ D (x + q • κ) κ - c κ` is continuous and hence interval-integrable on `0..r`.
The fundamental theorem of calculus gives `∫ q in 0..r, (D (x + q • κ) κ - c κ) = g r - g 0 =
h (x + r • κ) - h x - r * c κ`. Finally, the gradient constraint `D y κ ≤ c κ` makes the integrand
nonpositive everywhere on `[0, r]`, so the integral is nonpositive for `0 ≤ r`.
-/

namespace OMA.Sub6B55_JumpGainBound

open OMA.S_arxiv_2602_17823

private lemma main_proof : ∀ (n : ℕ) (K : Set (State n)) (c h : State n → ℝ)
    (D : State n → State n →L[ℝ] ℝ),
    IsCompact K → (∀ κ ∈ K, ‖κ‖ = 1) → ContinuousOn c K →
    (∀ κ ∈ K, 0 ≤ c κ) →
    Continuous D → (∀ y, HasFDerivAt h (D y) y) →
    (∀ y κ, κ ∈ K → D y κ ≤ c κ) →
    ∀ (x κ : State n) (r : ℝ), κ ∈ K → 0 ≤ r →
    h (x + r • κ) - h x - r * c κ =
      (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) ∧
    (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) ≤ 0 := by
  intro n K c h D _ _ _ _ hD_cont hh hbound x κ r hκ hr
  let g : ℝ → ℝ := fun q => h (x + q • κ) - q * c κ
  have hg_deriv : ∀ q ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt g (D (x + q • κ) κ - c κ) q := by
    intro q _
    have hsmul : HasDerivAt (fun t : ℝ => t • κ) κ q :=
      Eq.mp (congrArg (fun d => HasDerivAt (fun t : ℝ => t • κ) d q) (one_smul ℝ κ))
        ((hasDerivAt_id' q).smul_const κ)
    have hline : HasDerivAt (fun t : ℝ => x + t • κ) κ q := hsmul.const_add x
    have hcomp : HasDerivAt (fun t : ℝ => h (x + t • κ)) (D (x + q • κ) κ) q :=
      (hh (x + q • κ)).comp_hasDerivAt q hline
    have hcost : HasDerivAt (fun t : ℝ => t * c κ) (c κ) q :=
      Eq.mp (congrArg (fun d => HasDerivAt (fun t : ℝ => t * c κ) d q) (one_mul (c κ)))
        ((hasDerivAt_id' q).mul_const (c κ))
    exact hcomp.sub hcost
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ - c κ) := by
    have hline_cont : Continuous (fun q : ℝ => x + q • κ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hD_eval : Continuous (fun q : ℝ => D (x + q • κ) κ) :=
      (ContinuousLinearMap.apply ℝ ℝ κ).continuous.comp (hD_cont.comp hline_cont)
    exact hD_eval.sub continuous_const
  have hint : IntervalIntegrable (fun q : ℝ => D (x + q • κ) κ - c κ)
      MeasureTheory.volume 0 r := hcont.intervalIntegrable 0 r
  have hftc : (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) = g r - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have heq : h (x + r • κ) - h x - r * c κ =
      ∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ) := by
    rw [hftc]
    change h (x + r • κ) - h x - r * c κ =
      (h (x + r • κ) - r * c κ) - (h (x + (0 : ℝ) • κ) - 0 * c κ)
    rw [zero_smul, add_zero, zero_mul, sub_zero]
    ring
  refine ⟨heq, ?_⟩
  have hnonneg : 0 ≤ ∫ q in (0 : ℝ)..r, -(D (x + q • κ) κ - c κ) := by
    refine intervalIntegral.integral_nonneg hr fun q _ => ?_
    have hle : D (x + q • κ) κ ≤ c κ := hbound (x + q • κ) κ hκ
    linarith
  rw [intervalIntegral.integral_neg] at hnonneg
  linarith

end OMA.Sub6B55_JumpGainBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main :=
  OMA.Sub6B55_JumpGainBound.main_proof

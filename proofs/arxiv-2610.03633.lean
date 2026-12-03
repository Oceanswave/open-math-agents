import OMAStatements.S_arxiv_2610_03633
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2610.03633`: Sensitivity of a frozen linear tilt

By `μ`-strong monotonicity of `gy` and Cauchy–Schwarz (`real_inner_le_norm`), any two points
`y, z ∈ Y` satisfy `‖y - z‖ ≤ ‖gy y - gy z‖ / μ`.
1. From `gy (yt a) + t • a = 0` and `gy y₀ = 0`, we have `gy (yt a) - gy y₀ = -(t • a)`, so
   `‖yt a - y₀‖ ≤ t * ‖a‖ / μ ≤ t * Cf / μ`.
2. Similarly, `gy (yt a) - gy (yt a') = -(t • (a - a'))`, giving
   `‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖`.
3. Finally, `ht a - ht a' = t⁻¹ • (gx (yt a) - gx (yt a'))`; combining `L`-Lipschitz continuity
   of `gx` with the second bound cancels `t` and yields `‖ht a - ht a'‖ ≤ (L / μ) * ‖a - a'‖`.
-/

namespace OMA.S_arxiv_2610_03633.ProofAux

open scoped InnerProductSpace NNReal

private lemma norm_sub_le_of_strong_mono {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {gy : Y → Y} {μ : ℝ} (hμ : 0 < μ)
    (hmono : ∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ)
    (y z : Y) : ‖y - z‖ ≤ ‖gy y - gy z‖ / μ := by
  have h1 : μ * ‖y - z‖ ^ 2 ≤ ‖gy y - gy z‖ * ‖y - z‖ :=
    (hmono y z).trans (real_inner_le_norm (gy y - gy z) (y - z))
  have h2 : μ * ‖y - z‖ ≤ ‖gy y - gy z‖ := by
    by_cases h0 : ‖y - z‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖y - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [sq, ← mul_assoc] at h1
      exact le_of_mul_le_mul_right h1 hpos
  exact (le_div_iff₀ hμ).2 (by linarith)

private lemma main_proof : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (gy : Y → Y) (gx : Y → X) (fx : X) (μ t Cf : ℝ) (L : ℝ≥0),
    0 < μ → 0 < t →
    (∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ) →
    LipschitzWith L gx →
    ∀ (y₀ : Y) (yt : Y → Y), gy y₀ = 0 →
    (∀ a, gy (yt a) + t • a = 0) →
    ∀ a a' : Y, ‖a‖ ≤ Cf → ‖a'‖ ≤ Cf →
    let ht := fun b => fx + t⁻¹ • (gx (yt b) - gx y₀)
    ‖yt a - y₀‖ ≤ t * Cf / μ ∧
      ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ ∧
      ‖ht a - ht a'‖ ≤ ((L : ℝ) / μ) * ‖a - a'‖ := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht_pos hmono hgx y₀ yt hy₀ hyt a a' ha _
  have hbound1 : ‖yt a - y₀‖ ≤ t * Cf / μ := by
    have hgy : gy (yt a) - gy y₀ = -(t • a) := by
      rw [hy₀, sub_zero]
      exact eq_neg_of_add_eq_zero_left (hyt a)
    have hstep : ‖yt a - y₀‖ ≤ ‖gy (yt a) - gy y₀‖ / μ :=
      norm_sub_le_of_strong_mono hμ hmono (yt a) y₀
    rw [hgy, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
    exact hstep.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha ht_pos.le) hμ.le)
  have hbound2 : ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ := by
    have h1 : gy (yt a) = -(t • a) := eq_neg_of_add_eq_zero_left (hyt a)
    have h2 : gy (yt a') = -(t • a') := eq_neg_of_add_eq_zero_left (hyt a')
    have hgy' : gy (yt a) - gy (yt a') = -(t • (a - a')) := by
      rw [h1, h2, smul_sub]
      abel
    have hstep : ‖yt a - yt a'‖ ≤ ‖gy (yt a) - gy (yt a')‖ / μ :=
      norm_sub_le_of_strong_mono hμ hmono (yt a) (yt a')
    rw [hgy', norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_div_right_comm] at hstep
    exact hstep
  refine ⟨hbound1, hbound2, ?_⟩
  have hdiff : (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
      t⁻¹ • (gx (yt a) - gx (yt a')) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  have hlip : ‖gx (yt a) - gx (yt a')‖ ≤ (L : ℝ) * ‖yt a - yt a'‖ := by
    simpa only [dist_eq_norm] using hgx.dist_le_mul (yt a) (yt a')
  calc ‖(fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))‖
      = t⁻¹ * ‖gx (yt a) - gx (yt a')‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
    _ ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht_pos.le)
    _ ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbound2 L.coe_nonneg) (inv_nonneg.2 ht_pos.le)
    _ = (t⁻¹ * t) * (((L : ℝ) / μ) * ‖a - a'‖) := by ring
    _ = ((L : ℝ) / μ) * ‖a - a'‖ := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]

end OMA.S_arxiv_2610_03633.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main :=
  OMA.S_arxiv_2610_03633.ProofAux.main_proof

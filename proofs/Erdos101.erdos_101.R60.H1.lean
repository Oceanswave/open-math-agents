import OMAReductions.R_Erdos101_erdos_101_R60
import Mathlib

-- Credit: @Oceanswave

/-!
Archimedes–Steiner medial–antimedial homothety, signed-area hierarchy, and harmonic median division
for `Erdos101.erdos_101.R60.H1`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro _ _ _ _ _ _ _ _ _ A B₀ C
  dsimp only
  intro hA hM₁ hB₀ hM₂ hC hM₃
  have hG2 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      AffineMap.lineMap B₀ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ) :=
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hG3 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      AffineMap.lineMap C (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ) :=
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨AffineMap.lineMap_mem (2 / 3 : ℝ) hA hM₁,
    by rw [hG2]; exact AffineMap.lineMap_mem (2 / 3 : ℝ) hB₀ hM₂,
    by rw [hG3]; exact AffineMap.lineMap_mem (2 / 3 : ℝ) hC hM₃,
    AffineMap.lineMap_mem (2 : ℝ) hA hM₁, AffineMap.lineMap_mem (2 : ℝ) hB₀ hM₂,
    AffineMap.lineMap_mem (2 : ℝ) hC hM₃, hG2, hG3,
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    PiLp.ext fun i => by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    by simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring, ?_, ?_⟩
  · rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      show |(2 / 3 : ℝ)| = 2 / 3 by norm_num, show |1 - (2 / 3 : ℝ)| = 1 / 3 by norm_num]; ring
  · simp only [dist_left_lineMap, dist_right_lineMap, dist_lineMap_right, Real.norm_eq_abs]
    rw [show |(2 / 3 : ℝ)| = 2 / 3 by norm_num, show |1 - (2 : ℝ)| = 1 by norm_num,
      show |1 - (2 / 3 : ℝ)| = 1 / 3 by norm_num, show |(2 : ℝ)| = 2 by norm_num]; ring

import OMAReductions.R_Erdos101_erdos_101_R61
import Mathlib

-- Credit: @Oceanswave

/-!
Torricelli–Weitzenböck squared-distance formula, Torricelli equal-cevian law, and Napoleon's
equilateral centroid theorem for `Erdos101.erdos_101.R61.H1`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro _ _ _ A B₀ C P₁ P₂ P₃ s hs h10 h11 h20 h21 h30 h31
  dsimp only
  have hp10 : P₁ 0 = (B₀ 0 + C 0 - s * (C 1 - B₀ 1)) / 2 := by linarith
  have hp11 : P₁ 1 = (B₀ 1 + C 1 + s * (C 0 - B₀ 0)) / 2 := by linarith
  have hp20 : P₂ 0 = (C 0 + A 0 - s * (A 1 - C 1)) / 2 := by linarith
  have hp21 : P₂ 1 = (C 1 + A 1 + s * (A 0 - C 0)) / 2 := by linarith
  have hp30 : P₃ 0 = (A 0 + B₀ 0 - s * (B₀ 1 - A 1)) / 2 := by linarith
  have hp31 : P₃ 1 = (A 1 + B₀ 1 + s * (B₀ 0 - A 0)) / 2 := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · rw [hp10, hp11]; linear_combination (((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 4) * hs
  · rw [hp10, hp11]; linear_combination (((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 4) * hs
  · rw [hp10, hp11]; linear_combination (((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 2) * hs
  · rw [hp10, hp11, hp20, hp21]
    linear_combination (((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 - (A 0 - C 0) ^ 2 - (A 1 - C 1) ^ 2) / 4) * hs
  · rw [hp20, hp21, hp30, hp31]
    linear_combination (((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 - (B₀ 0 - A 0) ^ 2 - (B₀ 1 - A 1) ^ 2) / 4) * hs
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hp10, hp11, hp20, hp21, hp30, hp31]
    linear_combination (((A 0 + B₀ 0 - 2 * C 0) ^ 2 + (A 1 + B₀ 1 - 2 * C 1) ^ 2 -
      (B₀ 0 + C 0 - 2 * A 0) ^ 2 - (B₀ 1 + C 1 - 2 * A 1) ^ 2) / 36) * hs
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hp10, hp11, hp20, hp21, hp30, hp31]
    linear_combination (((B₀ 0 + C 0 - 2 * A 0) ^ 2 + (B₀ 1 + C 1 - 2 * A 1) ^ 2 -
      (C 0 + A 0 - 2 * B₀ 0) ^ 2 - (C 1 + A 1 - 2 * B₀ 1) ^ 2) / 36) * hs
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hp10, hp11, hp20, hp21]
    linear_combination (((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 4 -
      ((A 0 + B₀ 0 - 2 * C 0) ^ 2 + (A 1 + B₀ 1 - 2 * C 1) ^ 2) / 12) * hs
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hp10, hp20, hp30]; ring
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hp11, hp21, hp31]; ring

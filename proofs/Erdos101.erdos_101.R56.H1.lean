import OMAReductions.R_Erdos101_erdos_101_R56
import Mathlib

-- Credit: @Oceanswave

/-!
Euler–Von Staudt orthodiagonal quadrilateral law, Bretschneider–Coolidge quadrilateral area
formula, orthodiagonal line equivalence, and unique perpendicular foot (`Erdos101.erdos_101.R56.H1`).
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  intro _ _ hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hAC hB₀ hD hBD
  have hL1eq := OMA.R_Erdos101_erdos_101_R56.line_through (hB L₁ hL₁) hA hC hAC
  have hL2eq := OMA.R_Erdos101_erdos_101_R56.line_through (hB L₂ hL₂) hB₀ hD hBD
  have h1 : 2 * ((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1)) =
      (((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) -
        (((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2)) := by ring
  have h2 : 4 * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
      4 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) -
        ((((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) -
          (((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2))) ^ 2 := by ring
  refine ⟨h1, h2, ⟨?_, ?_⟩, ?_⟩
  · intro horth U hU V hV W hW Z hZ
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL1eq.symm ▸ hU)
    obtain ⟨v, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL1eq.symm ▸ hV)
    obtain ⟨w, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL2eq.symm ▸ hW)
    obtain ⟨z, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL2eq.symm ▸ hZ)
    have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by linarith
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (v - u) * (z - w) * hdot
  · intro hall
    have hdot := hall A hA C hC B₀ hB₀ D hD
    linarith
  · intro horth
    have hdet2 : ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) := by
      rw [horth] at h2; linear_combination h2 / 4
    have hpos : ∀ P Q : EuclideanSpace ℝ (Fin 2), P ≠ Q → (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≠ 0 :=
      fun P Q hne h => hne <| PiLp.ext (Fin.forall_fin_two.2
        ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]))).symm,
         (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]))).symm⟩)
    let Δ := (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)
    have hΔ : Δ ≠ 0 := fun h =>
      mul_ne_zero (hpos A C hAC) (hpos B₀ D hBD) (hdet2.symm.trans (by change Δ ^ 2 = 0; rw [h]; norm_num))
    let t := ((B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0)) / Δ
    let s := ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) / Δ
    have htΔ : t * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) =
        (B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0) := div_mul_cancel₀ _ hΔ
    have hsΔ : s * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) =
        (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) := div_mul_cancel₀ _ hΔ
    have hPeq : AffineMap.lineMap A C t = AffineMap.lineMap B₀ D s := by
      refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · apply mul_right_cancel₀ hΔ; dsimp only [Δ]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (C 0 - A 0) * htΔ - (D 0 - B₀ 0) * hsΔ
      · apply mul_right_cancel₀ hΔ; dsimp only [Δ]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (C 1 - A 1) * htΔ - (D 1 - B₀ 1) * hsΔ
    refine ⟨hdet2, AffineMap.lineMap A C t, AffineMap.lineMap_mem t hA hC,
      by rw [hPeq]; exact AffineMap.lineMap_mem s hB₀ hD, ?_⟩
    intro Q hQ1 hQ2
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL1eq.symm ▸ hQ1)
    obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL2eq.symm ▸ hQ2)
    have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
    have hut : (u - t) * Δ = 0 := by
      dsimp only [Δ]; linear_combination -(D 1 - B₀ 1) * hv0 + (D 0 - B₀ 0) * hv1 - htΔ
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hut).resolve_right hΔ)]

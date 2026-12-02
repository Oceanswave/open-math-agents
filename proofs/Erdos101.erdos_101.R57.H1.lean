import OMAReductions.R_Erdos101_erdos_101_R57
import Mathlib

-- Credit: @Oceanswave

/-!
Bodenmiller's equal-power law on the three diagonal-diameter circles and the Aubert–Steiner
orthocenter line theorem for complete quadrilaterals (`Erdos101.erdos_101.R57.H1`).
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57.H1 := by
  intro _ _ _ _ _ _ _ _ _ _ _ A₁ A₂ B₁ B₂ C₁ C₂ H H' _ _ hC₁1 _ hC₂2 hB₂2 _ hC₂3 hA₂3 hC₁4 _ _
    hH1 hH2 hH3 hH'1 hH'2 hH'3
  have hHab : (H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
      (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) := by
    linear_combination hH2 B₂ hB₂2 - hH1 A₂ hA₂3
  have hHbc : (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) =
      (H 0 - C₁ 0) * (H 0 - C₂ 0) + (H 1 - C₁ 1) * (H 1 - C₂ 1) := by
    linear_combination hH1 C₂ hC₂3 + hH3 C₁ hC₁1 - hH2 B₂ hB₂2
  have hHpab : (H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
      (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) := by
    linear_combination hH'3 B₂ hB₂2 - hH'2 A₂ hA₂3
  have hHpbc : (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) =
      (H' 0 - C₁ 0) * (H' 0 - C₂ 0) + (H' 1 - C₁ 1) * (H' 1 - C₂ 1) := by
    linear_combination hH'2 A₂ hA₂3 + hH'3 C₂ hC₂2 - hH'3 B₂ hB₂2 + hH'1 C₁ hC₁4
  have ho1 : (H 0 - H' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
      (H 1 - H' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 := by
    linear_combination hHpab - hHab
  refine ⟨⟨hHab, hHbc⟩, ⟨hHpab, hHpbc⟩, ⟨ho1, by linear_combination hHpbc - hHbc⟩, ?_⟩
  intro H'' hv hH''
  have ho3 : (H 0 - H'' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
      (H 1 - H'' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 := by
    linear_combination hH'' - hHab
  have hmul : ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) *
      (((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) ^ 2 + ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) ^ 2) = 0 := by
    linear_combination (((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) * (H'' 0 - H 0) -
        ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) * (H'' 1 - H 1)) * ho1 +
      (((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) * (H' 1 - H 1) -
        ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) * (H' 0 - H 0)) * ho3
  exact (mul_eq_zero.mp hmul).resolve_right hv

import SupportedPeriodBounds
import FixedContactSupportObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open OMA.S_oeis_a048820

def supportedCutoff (f : ℝ → ℝ) : Prop := ∀ z P : ℝ,0 < z → 0 < P →
    Supports (ordinate f) z P → Nondyadic (ordinate f z) →
    boundedPowers (bit (ordinate f z)) → longPatches (bit (ordinate f z))

theorem finite_from_cutoff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (geom : supportedCutoff f) : finiteRepeatTest := by
  apply (finite_iff_supported hf).mpr
  intro z P zp pp line nd
  exact repeat_from_scaled (scaled_from_cutoff (geom z P zp pp line nd))

theorem supported_approximations {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (geom : supportedCutoff f) {z P : ℝ} (zp : 0 < z) (pp : 0 < P)
    (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) (irr : Irrational (ordinate f z))
    (B D : ℕ) : ∃ (p : ℤ) (q : ℕ), B < q ∧
      (q:ℝ)*((q:ℝ)^2*|ordinate f z-(p:ℝ)/q|)^200 < 1/(2:ℝ)^D :=
  large_denominator_of_repeats irr (supported_ordinate_bounds hf zp.le nd).1
    (scaled_from_cutoff (geom z P zp pp line nd)) B D

#print axioms finite_from_cutoff
#print axioms supported_approximations
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


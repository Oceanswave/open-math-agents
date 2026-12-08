import AbnormalLowerFixedPoint
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MinkowskiSeparation.MixedGrowth.Chords Set OMA.S_oeis_a048820

theorem five_of_normal32 (normal:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → SimplyNormal32 x): type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  intro two
  obtain ⟨x,h,fx,bad⟩:=lower_abnormal hf two
  exact bad (normal f hf x h fx)

#print axioms five_of_normal32
end MinkowskiLocalSlopes.Mesh.Blocks.Base32


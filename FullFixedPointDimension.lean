import AllCrossingsDimension
import PublishedFixedLocalization
open private OMA.R_oeis_a048820_R1.crossing_preimage OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set OMA.S_oeis_a048820

private def leftPoints (f : ℝ→ℝ) : Set ℝ:={x∈Ioo (0:ℝ) (1/2) | f x=x}
private noncomputable def unscale (y : ℝ):=(13+y)/32
private noncomputable def reflect (x : ℝ):=1-x

theorem left_fixed_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH (leftPoints f) ≤ ENNReal.ofReal (49/50:ℝ) := by
  have sub : leftPoints f ⊆ unscale '' (f '' crossings f) := by
    rintro x ⟨hx,fx⟩
    obtain ⟨t,ht,hx',ft⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.solution f hf x hx fx) fx
    have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨ht.1.le,ht.2.le⟩
    rw [←hx',fx] at val_
    exact ⟨f t,⟨t,⟨ht,ft⟩,rfl⟩,val_.symm⟩
  have lips : LipschitzWith 1 unscale := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [unscale,Real.dist_eq]
    rw [show (13+a)/32-(13+b)/32=(a-b)/32 by ring,abs_div]
    norm_num
    linarith [abs_nonneg (a-b)]
  exact (dimH_mono sub).trans (((lips.dimH_image_le _)).trans (all_crossing_image_dimension hf))

/-- The full fixed-point set of Minkowski's question-mark function on the unit interval. -/
theorem fixed_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH {x∈Icc (0:ℝ) 1 | f x=x} ≤ ENNReal.ofReal (49/50:ℝ) := by
  let finite : Set ℝ:={0,1/2,1}
  have fin : finite.Finite:=by simp [finite]
  have cover : {x∈Icc (0:ℝ) 1 | f x=x} ⊆ (leftPoints f ∪ reflect '' leftPoints f) ∪ finite := by
    rintro x ⟨hx,fx⟩
    by_cases z : x=0
    · exact Or.inr (by simp [finite,z])
    by_cases e : x=1
    · exact Or.inr (by simp [finite,e])
    rcases lt_trichotomy x (1/2) with h|h|h
    · exact Or.inl (Or.inl ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm z),h⟩,fx⟩)
    · exact Or.inr (by simp [finite,h])
    · refine Or.inl (Or.inr ⟨1-x,⟨⟨by linarith [lt_of_le_of_ne hx.2 e],by linarith⟩,?_⟩,?_⟩)
      · rw [hf.2.2.2.1 x hx,fx]
      · unfold reflect;ring
  have lips : LipschitzWith 1 reflect:=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [reflect,Real.dist_eq]
    rw [show 1-a-(1-b)=-(a-b) by ring,abs_neg]
    simp
  apply le_trans (dimH_mono cover)
  rw [dimH_union,dimH_union,fin.countable.dimH_zero]
  exact max_le (max_le (left_fixed_dimension hf) (((lips.dimH_image_le _)).trans (left_fixed_dimension hf))) zero_le
#print axioms fixed_dimension
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve

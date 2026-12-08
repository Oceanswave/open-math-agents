import SublinearContactCutoffs
import TwoSidedFiniteCriterion
import ReversalDescent
import ExactReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 Bisection Rotation.Rauzy
open scoped Topology
noncomputable section

theorem no_fixed_contact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):=by
  rintro (peak|valley)
  · exact no_interior_fixed_peak hf (lower_peak hf half fx peak)
  · exact no_interior_fixed_peak hf (reflected_peak hf half fx valley)

theorem both_signs_near_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {U:Set ℝ} (near:U∈𝓝 x):
    (∃y∈U,y<f y) ∧ (∃y∈U,f y<y):=by
  have no:=no_fixed_contact hf half fx
  constructor
  · by_contra! fail
    apply no (Or.inl ?_)
    filter_upwards [near] with y h
    change f y-y ≤ f x-x
    rw [fx,sub_self];exact sub_nonpos.mpr (fail y h)
  · by_contra! fail
    apply no (Or.inr ?_)
    filter_upwards [near] with y h
    change f x-x ≤ f y-y
    rw [fx,sub_self];exact sub_nonneg.mpr (fail y h)

theorem native_contact_excluded:OMA.R_oeis_a048820_R1_H3_R17.H2:=by
  intro f hf
  rintro ⟨y,wy,fy,h⟩
  exact no_fixed_contact hf ⟨by linarith only [wy.1],by linarith only [wy.2]⟩ fy (h.imp And.left And.left)

theorem two_iff_reversed_edge {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):twoLower f ↔ ∃n i:ℕ,reversedEdge n i:=by
  rw [←integer_row_adjacent,two_iff_contact_or_reversal hf]
  refine or_iff_right ?_
  rintro ⟨x,wx,fx,h⟩
  exact no_fixed_contact hf ⟨by linarith only [wx.1],by linarith only [wx.2]⟩ fx h

theorem five_iff_no_reversed_edge:(type_of% @OMA.S_oeis_a048820.main) ↔ ∀ n i:ℕ,¬reversedEdge n i:=by
  rw [five_iff_signed_covers]
  constructor
  · intro all_ n i hit
    let hf:=MinkowskiConstruction.exists_question
    exact (unique_iff_signed_covers hf).mpr (all_ _ hf) ((two_iff_reversed_edge hf).mpr ⟨n,i,hit⟩)
  · intro absent f hf
    apply (unique_iff_signed_covers hf).mp
    intro two
    obtain ⟨n,i,hit⟩:=(two_iff_reversed_edge hf).mp two
    exact absent n i hit

theorem two_lower_force_nine {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (two:twoLower f):hasNine f:=by
  have row:=integer_row_adjacent.mpr ((two_iff_reversed_edge hf).mp two)
  exact nine_of_reversed_row hf row

theorem no_lower_contact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):¬lowerContact f:=by
  rintro ⟨x,wx,fx,h⟩
  exact no_fixed_contact hf ⟨by linarith only [wx.1],by linarith only [wx.2]⟩ fx h

theorem census_cap_unconditional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (K:ℕ):
    ((unitFixed f).Finite ∧ (unitFixed f).ncard ≤ 4*K+5) ↔ ∀k:ℕ,(reversedEdges (5+k)).card ≤ K:=
  census_cap hf (no_lower_contact hf) K

theorem exact_census_unconditional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (fin:(unitFixed f).Finite):
    ∀ᶠ k:ℕ in Filter.atTop,(unitFixed f).ncard=4*(reversedEdges (5+k)).card+5:=
  exact_census_eventually hf (no_lower_contact hf) fin

#print axioms census_cap_unconditional
#print axioms exact_census_unconditional
#print axioms no_fixed_contact
#print axioms both_signs_near_fixed
#print axioms native_contact_excluded
#print axioms five_iff_no_reversed_edge
#print axioms two_lower_force_nine
end
end MinkowskiSeparation.MixedGrowth.Chords


import RationalArcBoundaries
import TenMillionSignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem rational_lifts_finite {ι:Type*} (U:ι→Set ℝ) (S:Finset ι) (bound:∀ v∈S,rationalBoundary (U v))
    {a b:ℚ} (test:∀ r∈Icc a b,∃ v∈S,(r:ℝ)∈U v):
    Icc (a:ℝ) (b:ℝ) ⊆ ⋃ v∈S,U v:=by
  intro x wx
  by_cases irr:Irrational x
  · have high:x < (b:ℝ):=wx.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)
    have near:x∈closure (⋃ v∈S,U v):=by
      apply Metric.mem_closure_iff.mpr
      intro e ep
      have span:x < min (b:ℝ) (x+e):=lt_min high (by linarith only [ep])
      obtain ⟨r,xr,up⟩:=exists_rat_btwn span
      obtain ⟨rb,re⟩:=lt_min_iff.mp up
      have wr:r∈Icc a b:=⟨by exact_mod_cast wx.1.trans xr.le,by exact_mod_cast rb.le⟩
      obtain ⟨v,in_,hit⟩:=test r wr
      exact ⟨r,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩,by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr xr)];linarith only [re]⟩
    change x∈closure (⋃ v∈(↑S:Set ι),U v) at near
    rw [S.finite_toSet.closure_biUnion U] at near
    obtain ⟨v,h⟩:=mem_iUnion.mp near
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,bound v in_ x irr hit⟩⟩
  · obtain ⟨r,eq⟩:=Classical.not_not.mp irr
    rw [←eq] at wx ⊢
    obtain ⟨v,in_,hit⟩:=test r ⟨by exact_mod_cast wx.1,by exact_mod_cast wx.2⟩
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩

def rationalSignedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈sidedArc f Q dir v

theorem rational_signed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool):
    rationalSignedCover f Q dir ↔ signedCover f Q dir:=by
  constructor
  · rintro ⟨S,test⟩;refine ⟨S,?_⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_lifts_finite _ S (fun v _=>sided_rational_boundary hf Q dir v) test
  · rintro ⟨S,cover_⟩;refine ⟨S,?_⟩
    intro x w
    have wx:(x:ℝ)∈Icc (5/12:ℝ) (3/7):=by
      have l:((5/12:ℚ):ℝ)≤x:=Rat.cast_le.mpr w.1
      have r:(x:ℝ)≤((3/7:ℚ):ℝ):=Rat.cast_le.mpr w.2
      push_cast at l r;exact ⟨l,r⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ wx)
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact ⟨v,in_,hit⟩

theorem five_iff_rational_signed_covers : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ Q:ℕ,∀ dir:Bool,rationalSignedCover f Q dir:=by
  rw [five_iff_signed_covers]
  exact forall_congr' (fun _=>forall_congr' (fun hf=>forall_congr' (fun Q=>forall_congr' (fun dir=>(rational_signed_iff hf Q dir).symm))))

theorem rational_signed_range {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ} (limit:Q≤2^5716230) (dir:Bool):
    rationalSignedCover f Q dir:=(rational_signed_iff hf Q dir).mpr (signed_covers_through_ten hf limit dir)

#print axioms rational_lifts_finite
#print axioms rational_signed_iff
#print axioms five_iff_rational_signed_covers
#print axioms rational_signed_range
end MinkowskiSeparation.MixedGrowth.Chords


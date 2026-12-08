import SignedRowReversal
import NativeTwoContacts
open private MinkowskiSeparation.MixedGrowth.seed_bounds from SevenPointTangency
open private TwoLowerContacts.middle from NativeTwoContacts
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection
open scoped Topology

def lowerContact (f:ℝ→ℝ):Prop:=∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧
  (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)
def twoLower (f:ℝ→ℝ):Prop:=∃ a∈Ioo (5/12:ℝ) (3/7),∃ b∈Ioo (5/12:ℝ) (3/7),a < b ∧ f a=a ∧ f b=b

theorem contact_of_ordered_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (none:¬reversedRow)
    (two:twoLower f):lowerContact f:=by
  obtain ⟨a,wa,b,wb,ab,fa,fb⟩:=two
  let c:=(a+b)/2
  have ac:a < c:=by dsimp [c];linarith
  have cb:c < b:=by dsimp [c];linarith
  by_cases pos:∃ p∈Ioo (5/12:ℝ) c,p < f p
  · obtain ⟨p,wp,fp⟩:=pos
    refine ⟨b,wb,fb,Or.inr ?_⟩
    have near:Ioo c (3/7:ℝ)∈𝓝 b:=Ioo_mem_nhds cb wb.2
    filter_upwards [near] with t wt
    change f b-b ≤ f t-t
    rw [fb,sub_self];apply sub_nonneg.mpr
    exact le_of_not_gt (fun h=>none ((row_iff_graph hf).mpr ⟨p,t,wp.1,wp.2.trans wt.1,wt.2,fp,h⟩))
  · refine ⟨a,wa,fa,Or.inl ?_⟩
    have near:Ioo (5/12:ℝ) c∈𝓝 a:=Ioo_mem_nhds wa.1 ac
    filter_upwards [near] with t wt
    change f t-t ≤ f a-a
    rw [fa,sub_self];exact sub_nonpos.mpr (le_of_not_gt (fun h=>pos ⟨t,wt,h⟩))

theorem two_of_contact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (contact:lowerContact f):twoLower f:=by
  obtain ⟨x,wx,fx,up|down⟩:=contact
  · obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from up)
    let e:=min δ ((3/7:ℝ)-x)/2
    have ep:0 < e:=half_pos (lt_min dp (sub_pos.mpr wx.2))
    have d:e < δ:=by dsimp [e];linarith only [min_le_left δ ((3/7:ℝ)-x),dp]
    have h:x+e < 3/7:=by dsimp [e];linarith only [min_le_right δ ((3/7:ℝ)-x),wx.2]
    have near:x+e∈Metric.ball x δ:=by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ep] using d
    have y:=ball near
    change f (x+e)-(x+e) ≤ f x-x at y
    rw [fx,sub_self,sub_nonpos] at y
    rcases y.lt_or_eq with st|eq
    · have g:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
      rw [hf.2.2.1] at g;norm_num at g
      obtain ⟨b,bb,fb⟩:=TwoLowerContacts.middle hf (by linarith [wx.1]) (by norm_num) h (Or.inl ⟨st,by linarith only [g]⟩)
      exact ⟨x,wx,b,⟨by linarith [wx.1,bb.1],bb.2⟩,by linarith [bb.1],fx,fb⟩
    · exact ⟨x,wx,x+e,⟨by linarith [wx.1],h⟩,by linarith,fx,eq⟩
  · obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x ≤ f v-v}∈𝓝 x from down)
    let e:=min δ (x-(5/12:ℝ))/2
    have ep:0 < e:=half_pos (lt_min dp (sub_pos.mpr wx.1))
    have d:e < δ:=by dsimp [e];linarith only [min_le_left δ (x-(5/12:ℝ)),dp]
    have h:5/12 < x-e:=by dsimp [e];linarith only [min_le_right δ (x-(5/12:ℝ)),wx.1]
    have near:x-e∈Metric.ball x δ:=by rw [Metric.mem_ball,Real.dist_eq,show x-e-x= -e by ring,abs_neg,abs_of_pos ep];exact d
    have y:=ball near
    change f x-x ≤ f (x-e)-(x-e) at y
    rw [fx,sub_self,sub_nonneg] at y
    rcases y.lt_or_eq with st|eq
    · have g:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
      rw [hf.2.1] at g;norm_num at g
      obtain ⟨a,aa,fa⟩:=TwoLowerContacts.middle hf (by norm_num) (by linarith [wx.2]) h (Or.inl ⟨by linarith only [g],st⟩)
      exact ⟨a,⟨aa.1,by linarith [wx.2,aa.2]⟩,x,wx,by linarith [aa.2],fa,fx⟩
    · exact ⟨x-e,⟨h,by linarith [wx.2]⟩,x,wx,by linarith,eq.symm,fx⟩

theorem two_iff_contact_or_reversal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    twoLower f ↔ lowerContact f ∨ reversedRow:=by
  constructor
  · intro two;by_cases row:reversedRow
    · exact Or.inr row
    · exact Or.inl (contact_of_ordered_signs hf row two)
  · rintro (contact|row)
    · exact two_of_contact hf contact
    · obtain ⟨p,q,l,pq,r,fp,fq⟩:=(row_iff_graph hf).mp row
      obtain ⟨a,b,c,al,ab,bc,cr,fa,fb,fc⟩:=FanDecision.three_lower_of_reversal hf l pq r fp fq
      have wa:=MinkowskiSeparation.MixedGrowth.seed_bounds (lower_seed hf ⟨al,ab.trans (bc.trans cr)⟩ fa)
      have wb:=MinkowskiSeparation.MixedGrowth.seed_bounds (lower_seed hf ⟨al.trans ab,bc.trans cr⟩ fb)
      exact ⟨a,wa,b,wb,ab,fa,fb⟩

theorem two_iff_row_of_repeat_test (test:finiteRepeatTest) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    twoLower f ↔ reversedRow:=by
  rw [two_iff_contact_or_reversal hf]
  refine or_iff_right ?_
  rintro ⟨x,wx,fx,t⟩
  exact no_tangent_of_test test hf ⟨by linarith [wx.1],by linarith [wx.2]⟩ fx t

#print axioms two_iff_contact_or_reversal
#print axioms two_iff_row_of_repeat_test
end MinkowskiSeparation.MixedGrowth.Chords

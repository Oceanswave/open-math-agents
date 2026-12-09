import ReversePointwiseBound
import CanonicalEscapeCriterion
import FiniteCoverReversal
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set Filter
open scoped Topology

noncomputable def slopeProbe (C:ℝ) (m:ℕ) (v:ℕ×ℕ):Set ℝ:=
  if v.2<2^v.1 then {x | |point v.1 v.2-x|<1/((m:ℝ)+1) ∧ C*|point v.1 v.2-x| < |levelValue v.1 v.2-x|} else ∅
def outerBand (n:ℕ):Set ℝ:=Icc (5/12:ℝ) (3/7) ∩ (Ioo (endpoint false n) (endpoint true n))ᶜ

theorem slopeProbe_open (C:ℝ) (m:ℕ) (v:ℕ×ℕ):IsOpen (slopeProbe C m v):=by
  unfold slopeProbe
  split
  · apply IsOpen.inter (isOpen_lt ((continuous_const.sub continuous_id).abs) continuous_const)
    exact isOpen_lt (continuous_const.mul ((continuous_const.sub continuous_id).abs)) ((continuous_const.sub continuous_id).abs)
  · exact isOpen_empty

theorem moved_probe {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit_:x∈Icc (0:ℝ) 1)
    (ne:f x≠x) (C:ℝ) (m:ℕ):∃v:ℕ×ℕ,x∈slopeProbe C m v:=by
  obtain ⟨ix,box⟩:=graph_bracket_exists hf unit_
  obtain ⟨P,V⟩:=mesh_limits box
  have Z:Tendsto (fun n=>|point n (ix n)-x|) atTop (𝓝 0):=by simpa only [sub_self,abs_zero] using (P.sub_const x).abs
  have D:Tendsto (fun n=>|levelValue n (ix n)-x|) atTop (𝓝 |f x-x|):=(V.sub_const x).abs
  have K:Tendsto (fun n=>C*|point n (ix n)-x|) atTop (𝓝 0):=by simpa only [mul_zero] using Z.const_mul C
  obtain ⟨n,near_,steep⟩:=((Z.eventually_lt_const (show 0<1/((m:ℝ)+1) by positivity)).and
    (K.eventually_lt D (abs_pos.mpr (sub_ne_zero.mpr ne)))).exists
  exact ⟨(n,ix n),by simpa only [slopeProbe,if_pos (box n).1,mem_ofPred_eq] using And.intro near_ steep⟩

theorem secant_cover_of_unique (no:¬reversedRow) (C:ℝ) (n m:ℕ):
    ∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe C m v:=by
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨a,fa,branch⟩:=canonical_exists hf
  have half:=unit (seed 0 (branch 0))
  have as_:a∈Ioo (5/12:ℝ) (3/7):=by
    have W:=mem_cell.mp (seed 0 (branch 0))
    norm_num [Located] at W
    exact ⟨by linarith [W.1],by linarith [W.2]⟩
  have compact:IsCompact (outerBand n):=isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  apply compact.elim_finite_subcover _ (slopeProbe_open C m)
  intro x hx
  have hx':x∈Icc (5/12:ℝ) (3/7):=hx.1
  have xu:x∈Icc (0:ℝ) 1:=⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  apply mem_iUnion.mpr
  apply moved_probe hf xu _ C m
  intro fx
  have X:x∈Ioo (5/12:ℝ) (3/7):=by
    have w:=Bisection.lower_seed hf (show x∈Ioo (0:ℝ) (1/2) from ⟨by linarith [hx'.1],by linarith [hx'.2]⟩) fx
    have W:=mem_cell.mp w;norm_num [Located] at W
    exact ⟨by linarith [W.1],by linarith [W.2]⟩
  have neq:x≠a:=by rintro rfl;exact hx.2 (strictly_in_bracket hf fa (branch n))
  have both:twoLower _:= (lt_or_gt_of_ne neq).elim (fun h=>⟨x,X,a,as_,h,fx,fa⟩) (fun h=>⟨a,as_,x,X,h,fa,fx⟩)
  exact no (integer_row_adjacent.mpr ((two_iff_reversed_edge hf).mp both))

theorem five_iff_rational_secant_covers {C:ℝ} (big:36<C):(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe C m v:=by
  constructor
  · intro five
    exact secant_cover_of_unique (fun rev=>by obtain ⟨n,i,h⟩:=integer_row_adjacent.mp rev;exact (five_iff_no_reversed_edge.mp five n i) h) C
  · intro covers
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    let hf:=MinkowskiConstruction.exists_question
    obtain ⟨x,seed,fx,⟨u,off⟩,δ,dp,cap⟩:=reverse_local_witness hf (integer_row_adjacent.mpr ⟨n,i,rev⟩) (sub_pos.mpr big)
    obtain ⟨m,small⟩:=exists_nat_one_div_lt dp
    obtain ⟨S,cover_⟩:=covers u m
    have B:x∈outerBand u:=⟨⟨seed.1.le,seed.2.le⟩,fun h=>off (by rw [bracket_endpoints];exact ⟨h.1.le,h.2.le⟩)⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ B)
    obtain ⟨_,H⟩:=mem_iUnion.mp h
    unfold slopeProbe at H
    split at H
    next fit=>
      obtain ⟨A,F⟩:=mesh_value hf fit.le
      have P:=cap _ A (H.1.trans small)
      rw [F,show 36+(C-36)=C by ring] at P
      exact (not_lt_of_ge P) H.2
    next=>exact H
#print axioms moved_probe
#print axioms five_iff_rational_secant_covers
end MinkowskiSeparation.CenterGrowth

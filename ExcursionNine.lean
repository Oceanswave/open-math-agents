import ExcursionRecursion
open private MinkowskiSeparation.Bisection.Excursion.physical MinkowskiSeparation.Bisection.Excursion.vertical MinkowskiSeparation.Bisection.Excursion.orient_iff from NormalizedSplitLaw
open private MinkowskiSeparation.Bisection.Excursion.err_pos from ExcursionGridCriterion
open private MinkowskiSeparation.Bisection.Excursion.unit_image from SiblingChartRange
open private MinkowskiSeparation.Bisection.nine_reverse from FixedPointTangencies
namespace MinkowskiSeparation.Bisection.Excursion
open Set MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 MinkowskiSeparation.Bisection.FanDecision

private def Inner (s:Box):Prop:=
  0<s.b ∧ 0<s.d ∧ 5*s.b<12*s.a ∧ 5*s.d<12*s.c ∧ 7*s.a<3*s.b ∧ 7*s.c<3*s.d

private theorem inner_children {s:Box} (h:Inner s):Inner s.left ∧ Inner s.right:=by
  obtain ⟨b,d,l,r,v,w⟩:=h
  simp only [Inner,Box.left,Box.right];omega

private theorem inner_path (n:ℕ):Inner (path n):=by
  induction n with
  | zero=>unfold Inner path;decide +kernel
  | succ n ih=>rw [path];split <;> first | exact (inner_children ih).1 | exact (inner_children ih).2

private theorem chart_range {s:Box} (good:Inner s) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    5/12 < chart s u ∧ chart s u < 3/7:=by
  obtain ⟨b,d,l,r,v,w⟩:=good
  have bp:0<(s.b:ℝ):=by exact_mod_cast b
  have dp:0<(s.d:ℝ):=by exact_mod_cast d
  have pos:=blend_pos bp dp hu
  have left:=blend_pos (sub_pos.mpr (by exact_mod_cast l : (5:ℝ)*s.b<12*s.a)) (sub_pos.mpr (by exact_mod_cast r : (5:ℝ)*s.d<12*s.c)) hu
  have right:=blend_pos (sub_pos.mpr (by exact_mod_cast v : (7:ℝ)*s.a<3*s.b)) (sub_pos.mpr (by exact_mod_cast w : (7:ℝ)*s.c<3*s.d)) hu
  unfold chart Chart.frac
  unfold blend at pos left right
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> nlinarith only [left,right]

private theorem oriented_range (n:ℕ) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    5/12<outMap n u ∧ outMap n u<3/7:=by
  obtain ⟨l,r⟩:=inner_children (inner_path n)
  unfold outMap;split
  · exact chart_range r hu
  · exact chart_range l ⟨by linarith [hu.2],by linarith [hu.1]⟩

theorem nine_of_excursion {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ)
    (large:|f (medPoint n)-medPoint n| < critical f (medDen n) (outerDen (registers n)) (2^(17+n))):hasNine f:=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have e:0 < (outerDen (registers n):ℝ):=by exact_mod_cast epos n
  obtain ⟨u,hu,val,_⟩:=critical_attained (M:=(2:ℝ)^(17+n)) hf q e
  rw [←val,net] at large
  have hor:=MinkowskiSeparation.Bisection.Excursion.physical n hu
  have vert:=MinkowskiSeparation.Bisection.Excursion.vertical hf n hu
  have z:=MinkowskiSeparation.Bisection.Excursion.physical n (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  have zero:=oriented_range n (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  have bounds:=oriented_range n hu
  have non:=MinkowskiSeparation.Bisection.Excursion.err_pos hf n
  have up:0 ≤ f u/(2:ℝ)^(17+n):=div_nonneg (MinkowskiSeparation.Bisection.Excursion.unit_image hf hu).1 (by positivity)
  by_cases h:takeLeft (path n)
  · have sg:medPoint n ≤ f (medPoint n):=(MinkowskiSeparation.Bisection.Excursion.orient_iff hf n).mp h
    rw [abs_of_nonneg (sub_nonneg.mpr sg)] at large non
    simp only [if_pos h,span,zero_div] at z
    rw [if_pos h] at hor vert
    apply MinkowskiSeparation.Bisection.nine_reverse hf (a:=medPoint n) (b:=outMap n u) <;> linarith only [zero.1,z,bounds.2,hor,vert,non,up,large]
  · have sg:f (medPoint n) ≤ medPoint n:=le_of_lt (lt_of_not_ge (fun ht=>h ((MinkowskiSeparation.Bisection.Excursion.orient_iff hf n).mpr ht)))
    rw [abs_of_nonpos (sub_nonpos.mpr sg)] at large non
    simp only [if_neg h,span,zero_div] at z
    rw [if_neg h] at hor vert
    apply MinkowskiSeparation.Bisection.nine_reverse hf (a:=outMap n u) (b:=medPoint n) <;> linarith only [bounds.1,zero.2,z,hor,vert,non,up,large]

#print axioms nine_of_excursion
end MinkowskiSeparation.Bisection.Excursion

import RightRepellingExponent
import FixedPointTangencies
open private MinkowskiSeparation.Bisection.nine_reverse MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection Filter
open scoped Topology

theorem excludes_liouville {x:ℝ} (xp:0<x) (two:ExponentAtMostTwo x):¬Liouville x:=by
  obtain ⟨Q,sep⟩:=two 1 (by norm_num)
  apply nonliouville_of_cubic xp
  refine ⟨Q+1,?_⟩
  intro p q large cop
  have qp:0<q:=by omega
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  let r:ℚ:=⟨(p:ℤ),q,qp.ne',by simpa using cop⟩
  have rd:r.den=q:=rfl
  have val:(r:ℝ)=(p:ℝ)/q:=by rw [Rat.cast_def];change ((p:ℤ):ℝ)/q=(p:ℝ)/q;rw [Int.cast_natCast]
  have g:=sep r (show Q≤r.den by rw [rd];omega)
  rw [rd,val,show (2:ℝ)+1=(3:ℕ) by norm_num,Real.rpow_natCast] at g
  exact (one_div_le_one_div_of_le (pow_pos qr 3) (by nlinarith [pow_pos qr 3] : (q:ℝ)^3≤4*q^3)).trans g

theorem nine_of_exceptional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (no:¬ExponentAtMostTwo x):hasNine f:=by
  obtain ⟨l,r⟩:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  obtain ⟨down,up⟩:=liouville_forces_inward hf half fx no
  obtain ⟨a,la,ax,fa⟩:=down _ l
  obtain ⟨b,xb,br,fb⟩:=up _ r
  exact MinkowskiSeparation.Bisection.nine_reverse hf la (ax.trans xb) br fa fb

theorem nine_of_liouville {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):hasNine f:=
  nine_of_exceptional hf half fx (fun h=>excludes_liouville half.1 h li)

theorem tangency_exponent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (tangent:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):ExponentAtMostTwo x:=by
  rcases tangent with high|low
  · obtain ⟨d,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from high)
    apply exponent_left hf half fx (a:=x-d) (by linarith)
    intro v lo hi
    have mem:v∈Metric.ball x d:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hi)];linarith
    have h:=ball mem
    change f v-v≤f x-x at h
    linarith
  · obtain ⟨d,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x≤f v-v}∈𝓝 x from low)
    apply exponent_right hf half fx (b:=x+d) (by linarith)
    intro v lo hi
    have mem:v∈Metric.ball x d:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr lo)];linarith
    have h:=ball mem
    change f x-x≤f v-v at h
    linarith

#print axioms nine_of_liouville
#print axioms tangency_exponent
end MinkowskiSeparation.MixedGrowth


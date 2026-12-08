import ContactSecantOrder
import SupportingSlopePacking
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

theorem affine_chart_support {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Jump.Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z A:ℝ} (zp:0≤z) (ap:0≤A)
    (below:∀ r:ℝ,0≤r → f (ray s r)-f (ray s z)≤A*(ray s r-ray s z)):
    SupportingSlope.UpperLine (ordinate f) z (A*slope s z):=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (v:ℝ) (vp:0≤v):(s.m:ℝ)*f (ray s v)=s.j+ordinate f v:=
    Chart.reach_conjugacy reach f hf 1 v (by norm_num) vp (by linarith)
  have major:= (below r rp).trans (mul_le_mul_of_nonneg_left (ray_below_tangent det wr wz) ap)
  have h:=mul_le_mul_of_nonneg_left major (Nat.cast_nonneg (α:=ℝ) s.m)
  calc ordinate f r-ordinate f z = (s.m:ℝ)*(f (ray s r)-f (ray s z)):=by linarith only [value r rp,value z zp]
       _ ≤ (s.m:ℝ)*(A*((r-z)/(weight s z)^2)):=h
       _ = A*slope s z*(r-z):=by unfold slope;ring

theorem late_affine_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x A:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (ap:0≤A)
    (peak:IsLocalMax (fun t=>f t-A*t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m); let z:=param s x
      0 < z ∧ ray s z=x ∧ SupportingSlope.UpperLine (ordinate f) z (A*slope s z):=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-A*v ≤ f x-A*x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late
  let i:=address x m
  let s:=mesh m i
  obtain ⟨fit,L,R⟩:=fixed_interior hf unit fx nd m
  have bp:0 < s.b:=positive m i
  have ep:0 < s.d:=positive m (i+1)
  have det:=oriented m i fit
  obtain ⟨zp,atX⟩:=param_at_point (s:=s) bp ep L R
  refine ⟨zp,atX,affine_chart_support hf ⟨m,i,fit,rfl⟩ det bp zp.le ap ?_⟩
  intro r rp
  obtain ⟨p,q⟩:=ray_in_box bp ep det rp
  change point m i ≤ ray s r at p
  change ray s r ≤ point m (i+1) at q
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ) ≤ m:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  change point m i < x at L
  change x < point m (i+1) at R
  have near:ray s r∈Metric.ball x δ:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [p,q,L,R,width,small]
  have val:=ball near
  change f (ray s r)-A*ray s r ≤ f x-A*x at val
  rw [atX]
  linarith only [val]
#print axioms affine_chart_support
#print axioms late_affine_chart
end MinkowskiSeparation.MixedGrowth.Chords


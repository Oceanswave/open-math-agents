import ContactReturnTest
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
open scoped Topology

def SecantSupport (F:ℝ→ℝ) (s:Box) (z:ℝ):Prop:=∀ r:ℝ,0 ≤ r →
    F r-F z ≤ ((s.m:ℝ)/(weight s r*weight s z))*(r-z)

theorem secant_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z:ℝ} (pos:0 ≤ z)
    (equal:f (ray s z)=ray s z) (below:∀ r:ℝ,0 ≤ r → f (ray s r) ≤ ray s r):
    SecantSupport (ordinate f) s z:=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (t:ℝ) (p:0 ≤ t):(s.m:ℝ)*f (ray s t)=s.j+ordinate f t:=
    Chart.reach_conjugacy reach f hf 1 t (by norm_num) p (by linarith)
  have L:=value r rp
  have R:=value z pos
  rw [equal] at R
  have top:=mul_le_mul_of_nonneg_left (below r rp) (Nat.cast_nonneg (α:=ℝ) s.m)
  have exact_:ordinate f r-ordinate f z ≤ s.m*(ray s r-ray s z):=by linarith only [L,R,top]
  rw [ray_difference det wr.ne' wz.ne'] at exact_
  convert exact_ using 1 <;> ring

theorem secant_order {F:ℝ→ℝ} {s t:Box} {z u:ℝ} (zp:0 ≤ z) (up:0 ≤ u) (first:SecantSupport F s z)
    (last:SecantSupport F t u) (strict:(t.m:ℝ)/(weight t z*weight t u) < (s.m:ℝ)/(weight s z*weight s u)):
    z ≤ u:=by
  by_contra! reversed
  have a:=first u up
  have b:=last z zp
  rw [mul_comm (weight s u)] at a
  have cmp:=mul_lt_mul_of_pos_right strict (sub_pos.mpr reversed)
  linarith only [a,b,cmp]

theorem eventual_secants {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m);let z:=param s x
      0 < z ∧ ray s z=x ∧ SecantSupport (ordinate f) s z:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from peak)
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
  refine ⟨zp,atX,secant_chart hf ⟨m,i,fit,rfl⟩ det bp zp.le (by rw [atX,fx]) ?_⟩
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
  have v:=ball near
  change f (ray s r)-ray s r ≤ f x-x at v
  linarith only [v,fx]

#print axioms secant_order
#print axioms eventual_secants
end MinkowskiSeparation.MixedGrowth.Chords

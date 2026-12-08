import TangentContactBlocks
import RealFareyConjugacy
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

noncomputable def ordinate (f:ℝ→ℝ) (z:ℝ):ℝ:=f (z/(1+z))
noncomputable def weight (s:Box) (z:ℝ):ℝ:=s.b+s.d*z
noncomputable def ray (s:Box) (z:ℝ):ℝ:=Chart.frac s 1 z
noncomputable def slope (s:Box) (z:ℝ):ℝ:=(s.m:ℝ)/(weight s z)^2
def Supports (F:ℝ→ℝ) (z L:ℝ):Prop:=∀ r:ℝ,0 ≤ r → F r-F z ≤ L*(r-z)

theorem ray_difference {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:weight s r≠0) (hz:weight s z≠0):
    ray s r-ray s z=(r-z)/(weight s r*weight s z):=by
  have unit:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  simp only [ray,Chart.frac,mul_one,weight] at *
  rw [div_sub_div _ _ hr hz]
  congr 1
  linear_combination (r-z)*unit

theorem ray_below_tangent {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:0 < weight s r) (hz:0 < weight s z):
    ray s r-ray s z ≤ (r-z)/(weight s z)^2:=by
  rw [ray_difference det hr.ne' hz.ne']
  apply (div_le_div_iff₀ (mul_pos hr hz) (sq_pos_of_pos hz)).mpr
  rw [pow_two,←mul_assoc,←mul_assoc]
  apply (mul_le_mul_iff_left₀ hz).mpr
  dsimp [weight]
  nlinarith only [mul_nonneg (Nat.cast_nonneg s.d) (sq_nonneg (r-z))]

theorem chart_support {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Jump.Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z:ℝ} (pos:0 ≤ z)
    (equal:f (ray s z)=ray s z) (below:∀ r:ℝ,0 ≤ r → f (ray s r) ≤ ray s r):
    Supports (ordinate f) z (slope s z):=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (t:ℝ) (p:0 ≤ t):(s.m:ℝ)*f (ray s t)=s.j+ordinate f t:=
    Chart.reach_conjugacy reach f hf 1 t (by norm_num) p (by linarith)
  have a:=value r rp
  have b:=value z pos
  rw [equal] at b
  have ub:=mul_le_mul_of_nonneg_left (below r rp) (Nat.cast_nonneg (α:=ℝ) s.m)
  have cr:=mul_le_mul_of_nonneg_left (ray_below_tangent det wr wz) (Nat.cast_nonneg (α:=ℝ) s.m)
  unfold slope
  rw [div_mul_eq_mul_div]
  rw [mul_div_assoc'] at cr
  linarith only [a,b,ub,cr]

theorem support_order {F:ℝ→ℝ} {r z L M:ℝ} (rp:0 ≤ r) (zp:0 ≤ z) (ord:r < z)
    (first:Supports F r L) (second:Supports F z M):M ≤ L:=by
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr ord)).mp
  linarith only [first z zp,second r rp]

#print axioms ray_difference
#print axioms ray_below_tangent
#print axioms chart_support
#print axioms support_order
end MinkowskiSeparation.MixedGrowth.Chords

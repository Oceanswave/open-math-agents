import ContactTangentSlopes
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

noncomputable def param (s:Box) (x:ℝ):ℝ:=(s.b*x-s.a)/(s.c-s.d*x)

theorem param_at_point {s:Box} {x:ℝ} (bp:0 < s.b) (dp:0 < s.d)
    (l:(s.a:ℝ)/s.b < x) (r:x < (s.c:ℝ)/s.d):
    0 < param s x ∧ ray s (param s x)=x:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have L:0 < s.b*x-s.a:=by linarith only [(div_lt_iff₀ b).mp l]
  have R:0 < s.c-s.d*x:=by linarith only [(lt_div_iff₀ d).mp r]
  have pos:0 < param s x:=div_pos L R
  refine ⟨pos,?_⟩
  have e:(s.c-s.d*x)*param s x=s.b*x-s.a:=by
    rw [mul_comm,param,div_mul_cancel₀ _ R.ne']
  change (s.a*1+s.c*param s x)/(s.b*1+s.d*param s x)=x
  apply (div_eq_iff (by positivity : (s.b:ℝ)*1+s.d*param s x≠0)).mpr
  linarith only [e]

theorem ray_in_box {s:Box} (bp:0 < s.b) (dp:0 < s.d) (det:s.b*s.c=s.a*s.d+1)
    {r:ℝ} (rp:0 ≤ r): (s.a:ℝ)/s.b ≤ ray s r ∧ ray s r ≤ (s.c:ℝ)/s.d:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have w:0 < (s.b:ℝ)*1+s.d*r:=by positivity
  have delta:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  unfold ray Chart.frac
  constructor
  · apply (div_le_div_iff₀ b w).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (s.b:ℝ)*s.c-s.a*s.d by linarith) rp]
  · apply (div_le_div_iff₀ w d).mpr
    linarith only [delta]

theorem fixed_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨fit,L,R⟩:=fixed_cell hf unit fx nd n
  have avoid (j:ℕ) (size:j ≤ 2^n):point n j≠x:=by
    intro eq
    have v:=(mesh_value hf size).2
    rw [eq,fx] at v
    exact nd n j v
  exact ⟨fit,L.lt_of_ne (avoid _ fit.le),R.lt_of_ne (avoid _ (by omega)).symm⟩

theorem eventual_support {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m); let z:=param s x
      0 < z ∧ ray s z=x ∧ Supports (ordinate f) z (slope s z):=by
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
  refine ⟨zp,atX,chart_support hf ⟨m,i,fit,rfl⟩ det bp zp.le (by rw [atX,fx]) ?_⟩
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
  change f (ray s r)-ray s r ≤ f x-x at val
  linarith only [val,fx]

#print axioms fixed_interior
#print axioms eventual_support
end MinkowskiSeparation.MixedGrowth.Chords

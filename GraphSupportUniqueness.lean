import UniqueContactSlope
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

theorem graph_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (n:ℕ):
    let i:=address (f x) n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf dom unit.1 nd n
  let i:=address (f x) n
  have avoid (k:ℕ) (bound:k≤2^n):point n k≠x:=by
    intro eq
    have val:=(mesh_value hf bound).2
    rw [eq] at val
    exact nd n k val
  have L:point n i≤x:=(div_le_iff₀ (by exact_mod_cast positive n i : 0 < ((vertex n i).2:ℝ))).mpr loc.1
  have R:x≤point n (i+1):=(le_div_iff₀ (by exact_mod_cast positive n (i+1) : 0 < ((vertex n (i+1)).2:ℝ))).mpr loc.2
  exact ⟨sz,L.lt_of_ne (avoid _ sz.le),R.lt_of_ne (avoid _ (by omega)).symm⟩

theorem graph_affine_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x A:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (ap:0≤A)
    (peak:IsLocalMax (fun t=>f t-A*t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address (f x) m); let z:=param s x
      0 < z ∧ ray s z=x ∧ SupportingSlope.UpperLine (ordinate f) z (A*slope s z):=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-A*v ≤ f x-A*x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late
  let i:=address (f x) m
  let s:=mesh m i
  obtain ⟨fit,L,R⟩:=graph_interior hf dom unit nd m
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
theorem graph_support_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x A B:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (irr:Irrational (f x)) (nd:Nondyadic (f x)) (ap:0 < A) (bp:0 < B)
    (one:IsLocalMax (fun t=>f t-A*t) x) (two:IsLocalMax (fun t=>f t-B*t) x):A=B:=by
  obtain ⟨L,first⟩:=graph_affine_chart hf dom unit nd ap.le one
  obtain ⟨R,second⟩:=graph_affine_chart hf dom unit nd bp.le two
  let T:=max L R
  have rec_:=nondyadic_recurrent unit.1 nd
  obtain ⟨v,mono,visit⟩:=Nat.exists_strictMono_subsequence (P:=fun m=>T ≤ m ∧ bit (f x) m=false ∧ bit (f x) (m+1)=true)
    (fun n=>by
      obtain ⟨j,jge,z,o⟩:=recurring_zero_one rec_ (max (n+1) T)
      exact ⟨j,by omega,by omega,z,o⟩)
  let box_ (i:ℕ):=mesh (v i) (address (f x) (v i))
  let z (i:ℕ):=param (box_ i) x
  let g (i:ℕ):=slope (box_ i) (z i)
  have left (i:ℕ):0 < z i ∧ ray (box_ i) (z i)=x ∧ SupportingSlope.UpperLine (ordinate f) (z i) (A*g i):=
    first (v i) ((le_max_left ..).trans (visit i).1)
  have right (i:ℕ):SupportingSlope.UpperLine (ordinate f) (z i) (B*g i):=
    (second (v i) ((le_max_right ..).trans (visit i).1)).2.2
  have image (i:ℕ):ordinate f (z i)=suffixValue (f x) (v i):=by
    have fit:address (f x) (v i) < 2^(v i):=(graph_interior hf dom unit nd (v i)).1
    have eq:(box_ i).m*f (ray (box_ i) (z i))=(box_ i).j+ordinate f (z i):=
      Chart.reach_conjugacy ⟨v i,_,fit,rfl⟩ f hf 1 (z i) (by norm_num) (left i).1.le (by linarith [(left i).1])
    rw [(left i).2.1] at eq
    change ((2^(v i):ℕ):ℝ)*f x=(((address (f x) (v i)):ℕ):ℝ)+ordinate f (z i) at eq
    push_cast at eq
    unfold suffixValue
    linarith only [eq]
  have inject:Function.Injective z:=by
    intro i j eq
    exact mono.injective (suffix_injective irr ((image i).symm.trans ((congrArg (ordinate f) eq).trans (image j))))
  have range_ (i:ℕ):1/4 ≤ ordinate f (z i) ∧ ordinate f (z i) ≤ 1/2:=by
    rw [image]
    have c:=suffix_chart_bounds unit.1 (visit i).2.1 (visit i).2.2
    exact ⟨c.1,c.2.le⟩
  have cA (i:ℕ):1/8 ≤ A*g i ∧ A*g i ≤ 2:=compact_support_scale hf (left i).1.le (range_ i) (left i).2.2
  have cB (i:ℕ):1/8 ≤ B*g i ∧ B*g i ≤ 2:=compact_support_scale hf (left i).1.le (range_ i) (right i)
  exact le_antisymm
    (SupportingSlope.unique_supported_scale inject (fun i=>(left i).1.le) (by norm_num) bp
      (fun i=>(cB i).1) (fun i=>(cB i).2) right (fun i=>(left i).2.2))
    (SupportingSlope.unique_supported_scale inject (fun i=>(left i).1.le) (by norm_num) ap
      (fun i=>(cA i).1) (fun i=>(cA i).2) (fun i=>(left i).2.2) right)
#print axioms graph_interior
#print axioms graph_affine_chart
#print axioms graph_support_unique
end MinkowskiSeparation.MixedGrowth.Chords

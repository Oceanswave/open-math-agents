import TangentDigitBlocks
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow MinkowskiLocalSlopes.Mesh.Orbit.inherited from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology

theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]

theorem fixed_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n;i < 2^n ∧ point n i≤x ∧ x≤point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf ⟨unit.1,unit.2.le⟩ (by rw [fx];exact unit.1) (by rwa [fx]) n
  rw [fx] at sz loc
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n)).2:ℝ))).mpr loc.1,
    (le_div_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n+1)).2:ℝ))).mpr loc.2⟩

theorem supporting_blocks {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,∀ N l k:ℕ,¬above N l (block (bit x) m N) k:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late N l k test
  let i:=address x m
  let U:=2^N*i
  let j:=block (bit x) m N
  let M:ℝ:=2^(m+N)
  let P:=fun v=>point (m+N) (U+v)
  obtain ⟨fit,A,B⟩:=fixed_cell hf unit fx nd m
  change i < 2^m at fit
  change point m i≤x at A;change x≤point m (i+1) at B
  have w:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have s:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ)≤ m:=by exact_mod_cast late
    nlinarith only [s,mul_le_mul_of_nonneg_right tm dp.le,dp])
  have UB:U+2^N≤2^(m+N):=by
    rw [pow_add,mul_comm (2^m)]
    dsimp [U];rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ fit
  have endpoints (v:ℕ) (sz:v≤2^N):(U:ℝ)+v≤M*P v:=by
    have left:=point_order (n:=m+N) (show U≤U+v by omega) (by omega)
    have right_:=point_order (n:=m+N) (show U+v≤U+2^N by omega) UB
    rw [show U+2^N=2^N*(i+1) by dsimp [U];ring,MinkowskiLocalSlopes.Mesh.Orbit.inherited] at right_
    change point (m+N) (2^N*i)≤P v at left
    rw [MinkowskiLocalSlopes.Mesh.Orbit.inherited] at left
    change P v≤point m (i+1) at right_
    have ev:=ball (show P v∈Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [A,B,left,right_,w,small])
    change f (P v)-P v≤f x-x at ev
    have fixedV:= (mesh_value hf (n:=m+N) (i:=U+v) (by omega)).2
    change f (P v)=((U+v:ℕ):ℝ)/M at fixedV
    rw [fx,fixedV] at ev
    have mp:0 < M:=by dsimp [M];positivity
    have z:((U+v:ℕ):ℝ)/M≤P v:=by linarith
    simpa only [Nat.cast_add,mul_comm] using (div_le_iff₀ mp).mp z
  have idx:address x (m+N)=U+j:=block_address unit.1 m N
  obtain ⟨_,F,_⟩:=fixed_cell hf unit fx nd (m+N)
  have dy:=(cell_address unit.1 (m+N)).2
  rw [idx] at F dy
  change P j≤x at F
  have u:M*P j < (U:ℝ)+j+1:=(mul_le_mul_of_nonneg_left F (show 0≤M by dsimp [M];positivity)).trans_lt
    (by simpa only [Nat.cast_add] using dy)
  obtain ⟨ab,bc,ch⟩:=chord_slope fit test
  exact chord_excludes ab bc (endpoints l (by exact test.1.le.trans (test.2.1.le.trans test.2.2.1)))
    (endpoints k test.2.2.1) u ch

#print axioms supporting_blocks
end MinkowskiSeparation.MixedGrowth.Chords


import BirthFanPeak
import CensusBrackets
import DyadicFanCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
noncomputable def disp (n j:ℕ):ℝ:=(j:ℝ)/2^n-point n j

theorem values {n i:ℕ} (sz:i+1<2^n) (t:ℕ):
    let j:=i+1;let J:=2^t*j
    let q:=den n j;let b:=den n i;let d:=den n (i+2)
    disp (n+t) J=disp n j ∧
    disp (n+t) (J-1)=disp n j+gap q b (2^n) t ∧
    disp (n+t) (J+1)=disp n j-gap q d (2^n) t := by
  let j:=i+1
  let J:=2^t*j
  have pow0:0<(2:ℕ)^t:=Nat.two_pow_pos _
  have pos:0<J:=Nat.mul_pos pow0 (by dsimp [j];omega)
  have fit:J<2^(n+t):=by rw [pow_add,mul_comm (2^n)];exact Nat.mul_lt_mul_of_pos_left sz pow0
  have id:J-1+1=J:=by omega
  obtain ⟨left,mid,right⟩:=fan_vertices n i t
  change vertex (n+t) J=vertex n j at mid
  change vertex (n+t) (J-1)=fanNeighbor (vertex n i) (vertex n j) t at left
  change vertex (n+t) (J+1)=fanNeighbor (vertex n (i+2)) (vertex n j) t at right
  have point_ :point (n+t) J=point n j:=by unfold point;rw [mid]
  have ord_ :(J:ℝ)/2^(n+t)=(j:ℝ)/2^n:=by dsimp [J];push_cast;rw [pow_add];field_simp
  have D:disp (n+t) J=disp n j:=by unfold disp;rw [point_,ord_]
  have W:=width (n+t) J fit
  have V:=width (n+t) (J-1) (by omega)
  rw [id] at V
  rw [mid,right] at W
  rw [mid,left] at V
  have B:point (n+t) J-point (n+t) (J-1)=1/((den n j:ℝ)*((den n i:ℝ)+t*den n j)):=by
    simpa only [fanNeighbor,den,Nat.cast_add,Nat.cast_mul,mul_comm] using V
  have C:point (n+t) (J+1)-point (n+t) J=1/((den n j:ℝ)*((den n (i+2):ℝ)+t*den n j)):=by
    simpa only [fanNeighbor,den,Nat.cast_add,Nat.cast_mul] using W
  refine ⟨D,?_,?_⟩
  · change disp (n+t) (J-1)=disp n j+gap (den n j) (den n i) (2^n) t
    rw [←D];unfold disp gap
    rw [Nat.cast_sub pos,Nat.cast_one,sub_div,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    linarith only [B]
  · change disp (n+t) (J+1)=disp n j-gap (den n j) (den n (i+2)) (2^n) t
    rw [←D];unfold disp gap
    rw [Nat.cast_add,Nat.cast_one,add_div,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    linarith only [C]

theorem above {n j:ℕ} (sz:j≤2^n):higher n j ↔ 0<disp n j:=by
  let hf:=MinkowskiConstruction.exists_question
  rw [sign_mesh hf sz,disp,sub_pos,(mesh_value hf sz).2]

theorem seed_edge_signs {k j:ℕ}:
    reversedEdge (5+k) j ↔ (13*2^k≤j ∧ j<14*2^k) ∧ 0<disp (5+k) j ∧ disp (5+k) (j+1)<0 := by
  rw [←mem_reversedEdges,←falls_are_reversals]
  simp only [falling,Finset.mem_filter,Finset.mem_Ico]
  by_cases w:13*2^k≤j ∧ j<14*2^k
  · simp only [w,true_and]
    have fit:=seed_fits k
    have z:=seed_nonzero MinkowskiConstruction.exists_question k (j+1) (by omega) (by omega)
    rw [(mesh_value MinkowskiConstruction.exists_question (by omega : j+1≤2^(5+k))).2] at z
    have nz:disp (5+k) (j+1)≠0:=sub_ne_zero.mpr z
    rw [above (by omega),above (by omega)]
    simp only [not_lt];exact and_congr_right (fun _=>⟨fun v=>v.lt_of_ne nz,fun v=>v.le⟩)
  · simp [w]

#print axioms values
#print axioms seed_edge_signs
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan


import FareySlopeOscillation
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.FareySlopes
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology

private theorem choose_child {n j:ℕ} (sz:j < 2^n) {x:ℝ}
    (lo:point n j ≤ x) (hi:x ≤ point n (j+1)):
    ∃ k:ℕ,k < 2^(n+1) ∧ (mesh (n+1) k=(mesh n j).left ∨ mesh (n+1) k=(mesh n j).right) ∧
      point (n+1) k ≤ x ∧ x ≤ point (n+1) (k+1):=by
  have even (i:ℕ):point (n+1) (2*i)=point n i:=by simp only [point,even_vertex]
  by_cases h:x ≤ point (n+1) (2*j+1)
  · exact ⟨2*j,by rw [pow_succ];omega,Or.inl (mesh_left ..),(even j).trans_le lo,h⟩
  · refine ⟨2*j+1,by rw [pow_succ];omega,Or.inr (mesh_right ..),(le_of_not_ge h),?_⟩
    rw [show 2*j+1+1=2*(j+1) by omega,even];exact hi

theorem near_derivative {f:ℝ→ℝ} {x L:ℝ} (der:HasDerivAt f L x) {ε:ℝ} (ep:0 < ε):
    ∃ δ>0,∀ y:ℝ,|y-x| < δ → |f y-f x-(y-x)*L| ≤ ε*|y-x|:=by
  obtain ⟨d,dp,all⟩:=Metric.eventually_nhds_iff.mp (der.isLittleO.bound ep)
  refine ⟨d,dp,fun y hy=>?_⟩
  simpa only [Real.norm_eq_abs,smul_eq_mul] using all (y:=y) (by simpa only [Real.dist_eq] using hy)

private theorem cell_slope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x L ε δ:ℝ}
    (approx_:∀ y:ℝ,|y-x| < δ → |f y-f x-(y-x)*L| ≤ ε*|y-x|)
    {n j:ℕ} (sz:j < 2^n) (lo:point n j ≤ x) (hi:x ≤ point n (j+1))
    (small:1/((n:ℝ)+1) < δ):
    (L-ε)*(mesh n j).m ≤ ((mesh n j).b:ℝ)*(mesh n j).d ∧
      ((mesh n j).b:ℝ)*(mesh n j).d ≤ (L+ε)*(mesh n j).m:=by
  let a:=point n j
  let b:=point n (j+1)
  have w:b-a < δ:=(MinkowskiLocalSlopes.Mesh.Orbit.narrow n j sz).trans_lt small
  have al:a ≤ x:=lo
  have br:x ≤ b:=hi
  have ea:=approx_ a (by rw [abs_of_nonpos (sub_nonpos.mpr al)];linarith only [w,br])
  have eb:=approx_ b (by rw [abs_of_nonneg (sub_nonneg.mpr br)];linarith only [w,al])
  rw [abs_of_nonpos (sub_nonpos.mpr al)] at ea
  rw [abs_of_nonneg (sub_nonneg.mpr br)] at eb
  obtain ⟨la,ra⟩:=abs_le.mp ea
  obtain ⟨lb,rb⟩:=abs_le.mp eb
  have bounds:(L-ε)*(b-a) ≤ f b-f a ∧ f b-f a ≤ (L+ε)*(b-a):=by
    constructor <;> nlinarith only [la,ra,lb,rb]
  let M:ℝ:=(2:ℝ)^n
  let P:ℝ:=((mesh n j).b:ℝ)*(mesh n j).d
  have Mp:0 < M:=by dsimp [M];positivity
  have Pp:0 < P:=by
    dsimp only [P,mesh]
    exact mul_pos (by exact_mod_cast positive n j) (by exact_mod_cast positive n (j+1))
  have dy:f b-f a=1/M:=by
    dsimp only [a,b,M]
    rw [(mesh_value hf (show j+1 ≤ 2^n by omega)).2,(mesh_value hf sz.le).2,Nat.cast_add,Nat.cast_one]
    ring
  have farey:b-a=1/P:=width n j sz
  rw [dy,farey,mul_one_div,mul_one_div,div_le_div_iff₀ Pp Mp,div_le_div_iff₀ Mp Pp,one_mul] at bounds
  simpa only [mesh,Nat.cast_pow,Nat.cast_ofNat,M,P] using bounds

theorem no_positive_derivative {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x L:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (lp:0 < L):¬HasDerivAt f L x:=by
  intro der
  obtain ⟨δ,dp,bound⟩:=near_derivative der (show 0 < L/20 by positivity)
  obtain ⟨N,small⟩:=exists_nat_one_div_lt dp
  have good (n j:ℕ) (large:N ≤ n) (sz:j < 2^n) (lo:point n j ≤ x) (hi:x ≤ point n (j+1)):
      inBand (mesh n j) (L-L/20):=by
    have small':1/((n:ℝ)+1) < δ:=lt_of_le_of_lt (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right large 1)) small
    obtain ⟨v,w⟩:=cell_slope hf bound sz lo hi small'
    have p:0 ≤ L*((mesh n j).m:ℝ):=mul_nonneg lp.le (Nat.cast_nonneg _)
    exact ⟨v,by nlinarith only [w,p]⟩
  obtain ⟨j,hj,low,hi,_,_⟩:=locate hf dom N
  obtain ⟨k,hk,step,lk,rk⟩:=choose_child hj low hi
  obtain ⟨u,hu,step',lu,ru⟩:=choose_child hk lk rk
  exact three_level_oscillation (positive N j) (positive N (j+1)) step step' _
    ⟨good _ _ le_rfl hj low hi,good _ _ (by omega) hk lk rk,good _ _ (by omega) hu lu ru⟩
#print axioms no_positive_derivative
end MinkowskiSeparation.FareySlopes


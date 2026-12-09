import FullSiblingDisplacement
import SiblingShapeEnvelope
import CalibratedSiblingCost
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth OMA.S_oeis_a048820 Set

theorem spatial_radius {n i:ℕ} (fit:i+2 ≤ 2^n) {x:ℝ} (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:ℝ:=den n (i+1)
    let d:ℝ:=if point n (i+1) ≤ x then den n (i+2) else den n i
    q^2*|x-point n (i+1)| *d ≤ q:=by
  let q:ℝ:=den n (i+1)
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  by_cases side:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n (i+2)
    have W:=width n (i+1) (by omega)
    change point n (i+2)-point n (i+1)=1/(q*d) at W
    have T:x-point n (i+1) ≤ 1/(q*d):=by linarith only [W,R]
    have A:=(le_div_iff₀ (mul_pos qp dp)).mp T
    simp only [if_pos side,abs_of_nonneg (sub_nonneg.mpr side)]
    change q^2*(x-point n (i+1))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]
  · let d:ℝ:=den n i
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n i
    have W:=width n i (by omega)
    change point n (i+1)-point n i=1/(d*q) at W
    have T:point n (i+1)-x ≤ 1/(d*q):=by linarith only [W,L]
    have A:=(le_div_iff₀ (mul_pos dp qp)).mp T
    simp only [if_neg side,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge side))]
    change q^2* (-(x-point n (i+1)))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]

theorem full_shaped_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2 ≤ 2^n) (ld:den n i<den n (i+1)) (rd:den n (i+2)<den n (i+1))
    (x:ℝ) (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:=den n (i+1)
    let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))| ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*|x-point n (i+1)|:=by
  let q:=den n (i+1)
  let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
  let v:ℝ:=(q:ℝ)^2*|x-point n (i+1)|
  let θ:ℝ:=(d:ℝ)/q
  let Y:=1-v*(d:ℝ)/q+v
  have pos:0<(q:ℝ):=by exact_mod_cast positive n (i+1)
  have LT:d<q:=by dsimp only [d,q];split <;> assumption
  have u:0 ≤ v:=by dsimp [v];positivity
  have θpos:0 ≤ θ:=by dsimp [θ];positivity
  have θone:θ ≤ 1:=(div_le_one pos).mpr (by exact_mod_cast LT.le)
  have B:=spatial_radius fit L R
  have int_:v*(d:ℝ) ≤ q:=by
    simpa only [q,d,v,Nat.cast_ite] using B
  have eq:Y=1+(1-θ)*v:=by dsimp [Y,θ];ring
  have py:0<Y:=by rw [eq];nlinarith only [mul_nonneg (sub_nonneg.mpr θone) u]
  have arg:v/Y∈Icc (0:ℝ) 1:=⟨div_nonneg u py.le,(div_le_one py).mpr (by dsimp [Y];linarith only [(div_le_one pos).mpr int_])⟩
  obtain ⟨K,group⟩:=angle_group LT
  have shape:=shape_envelope hf (angle q d/64) K arg θpos group
  have cancel_:(1-(1-θ)*(v/Y))*Y=1:=by field_simp;linarith only [eq]
  have V:=mul_le_mul_of_nonneg_right shape py.le
  rw [mul_assoc,cancel_,mul_one,mul_assoc,div_mul_cancel₀ _ py.ne'] at V
  have E:=full_sibling_displacement hf fit ld.le rd.le x
  have img:(2:ℝ)^n*|f x-f (point n (i+1))|=f (v/Y):=by
    simpa only [q,d,v,Y,Nat.cast_ite] using E B
  change _ ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*_
  rw [img,mul_assoc]
  exact V
#print axioms spatial_radius
#print axioms full_shaped_endpoint
end MinkowskiSeparation.CenterGrowth.Sibling

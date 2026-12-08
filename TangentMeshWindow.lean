import SevenPointTangency
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology

def negativeWindow (x:ℝ) (n:ℕ):Prop:=
  let i:=address x n
  0 < i ∧ i+2≤2^n ∧ ((i-1:ℕ):ℝ)≤(2:ℝ)^n*point n (i-1) ∧
    ((i+2:ℕ):ℝ)≤(2:ℝ)^n*point n (i+2) ∧ (2:ℝ)^n*point n i < (i:ℝ)+1

theorem interior_max_window {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (wide:x∈Icc (1/4:ℝ) (3/4)) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ N:ℕ,∀ n≥N,negativeWindow x n:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from peak)
  obtain ⟨k,hk⟩:=exists_nat_gt (2/δ)
  refine ⟨max k 16,?_⟩
  intro n late
  let i:=address x n
  have kn:k≤n:=(le_max_left ..).trans late
  have nn:16≤n:=(le_max_right ..).trans late
  have xp:0≤x:=by linarith [wide.1]
  have xu:x < 1:=by linarith [wide.2]
  have big:(16:ℝ)≤2^n:=by
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega : 4≤n))
  obtain ⟨lo,hi⟩:=cell_address xp n
  change (i:ℝ)≤(2:ℝ)^n*x at lo;change (2:ℝ)^n*x < (i:ℝ)+1 at hi
  have ip:0 < i:=by
    exact_mod_cast (by nlinarith only [hi,big,mul_le_mul_of_nonneg_left wide.1 (show (0:ℝ)≤2^n by positivity)] : (0:ℝ) < i)
  have sz:i+2≤2^n:=by
    exact_mod_cast (by nlinarith only [lo,big,mul_le_mul_of_nonneg_left wide.2 (show (0:ℝ)≤2^n by positivity)] : (i:ℝ)+2≤2^n)
  have back:i-1+1=i:=by omega
  have P:0 < (2:ℝ)^n:=by positivity
  have D:0 < (n:ℝ)+1:=by positivity
  have small:2/((n:ℝ)+1) < δ:=(div_lt_iff₀ D).mpr (by
    have h:2 < (k:ℝ)*δ:=(div_lt_iff₀ dp).mp hk
    have g: (k:ℝ)≤n:=by exact_mod_cast kn
    nlinarith only [h,mul_le_mul_of_nonneg_right g dp.le,dp])
  obtain ⟨_,inside⟩:=located_address hf ⟨xp,xu.le⟩ (by rw [fx];exact xp) (by rwa [fx]) n
  rw [fx] at inside
  have L:point n i≤x:=(div_le_iff₀ (by exact_mod_cast positive n i : 0 < ((vertex n i).2:ℝ))).mpr inside.1
  have R:x≤point n (i+1):=(le_div_iff₀ (by exact_mod_cast positive n (i+1) : 0 < ((vertex n (i+1)).2:ℝ))).mpr inside.2
  have widthL:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n (i-1) (by omega)
  have widthM:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i (by omega)
  have widthR:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n (i+1) (by omega)
  rw [back] at widthL
  have adj (j:ℕ) (jv:j < 2^n):point n j≤point n (j+1):=by
    have w:=width n j jv
    have h:0≤(1:ℝ)/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith
  have boundsL:=adj (i-1) (by omega);rw [back] at boundsL
  have boundsR:=adj (i+1) (by omega)
  have get (j:ℕ) (fit:j≤2^n) (near:|point n j-x| < δ): (j:ℝ)≤(2:ℝ)^n*point n j:=by
    have ev:=ball (show point n j ∈ Metric.ball x δ by rwa [Metric.mem_ball,Real.dist_eq])
    change f (point n j)-point n j≤f x-x at ev
    rw [fx,(mesh_value hf fit).2] at ev
    have le:(j:ℝ)/(2:ℝ)^n≤point n j:=by linarith
    simpa only [mul_comm] using (div_le_iff₀ P).mp le
  refine ⟨ip,sz,get _ (by omega) ?_,get _ sz ?_,(mul_le_mul_of_nonneg_left L P.le).trans_lt hi⟩
  · change |point n (i-1)-x| < δ
    rw [div_eq_mul_inv] at small widthL widthM
    rw [abs_of_nonpos (by linarith)]
    linarith only [small,widthL,widthM,R]
  · change |point n (i+1+1)-x| < δ
    rw [div_eq_mul_inv] at small widthM widthR
    rw [abs_of_nonneg (by linarith)]
    linarith only [small,widthM,widthR,L]

theorem max_window {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ N:ℕ,∀ n≥N,negativeWindow x n:=by
  obtain ⟨l,r⟩:=mem_cell.mp (lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l r
  exact interior_max_window hf ⟨by linarith,by linarith⟩ fx (fun n j=>Orbit.no_left_dyadic hf half fx n j) peak

#print axioms interior_max_window
#print axioms max_window
end MinkowskiSeparation.MixedGrowth


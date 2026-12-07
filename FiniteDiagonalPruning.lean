import BoundedTreeCertificate
import QuadraticFixedClassification
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
private theorem dyadic_small (n:ℕ) : (1:ℝ)/2^n≤1/((n:ℝ)+1):=by
  have aux : n+1≤2^n:=by induction n with
                           | zero=>decide
                           | succ n ih=>rw [pow_succ];omega
  have real_ : (n:ℝ)+1≤2^n:=by exact_mod_cast aux
  exact one_div_le_one_div_of_le (by positivity) real_

theorem live_vertex_dist {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (hi:i<2^n)
    {z:ℝ} (hit:Located n i z) (live:Live (mesh n i)) :
    |point n i-z|≤2/((n:ℝ)+1) ∧ |f (point n i)-z|≤1/((n:ℝ)+1):=by
  obtain ⟨w,⟨left,right,down,up⟩,_⟩:=track_of_live hi live
  have b : 0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have d : 0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  have l : point n i≤w:=(div_le_iff₀ b).mpr left
  have r : w≤point n (i+1):=(le_div_iff₀ d).mpr right
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i hi
  have m : 0<(2:ℝ)^n:=by positivity
  change (i:ℝ)≤((2^n:ℕ):ℝ)*w at down
  change ((2^n:ℕ):ℝ)*w≤(i:ℝ)+1 at up
  push_cast at down up
  have wl : (i:ℝ)/2^n≤w:=(div_le_iff₀ m).mpr (by linarith only [down])
  have wu : w≤((i:ℝ)+1)/2^n:=(le_div_iff₀ m).mpr (by linarith only [up])
  have zl : (i:ℝ)/2^n≤z:=(div_le_iff₀ m).mpr (by linarith only [hit.1])
  have zu : z≤((i:ℝ)+1)/2^n:=(le_div_iff₀ m).mpr (by linarith only [hit.2])
  rw [add_div] at wu zu
  have small:=dyadic_small n
  have dbl : (2:ℝ)/((n:ℝ)+1)=1/((n:ℝ)+1)+1/((n:ℝ)+1):=by ring
  obtain ⟨_,image⟩:=mesh_value hf hi.le
  rw [image,dbl]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [l,r,width,wl,wu,zl,zu,small,show 0≤(1:ℝ)/((n:ℝ)+1) by positivity]

theorem eventually_no_live {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:z∈Icc (0:ℝ) 1)
    (ne:f z≠z) : ∃ N:ℕ,∀ n:ℕ,N≤n → ∀ i:ℕ,i<2^n → Located n i z → ¬Live (mesh n i):=by
  let gap:=|f z-z|
  have gp : 0<gap:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨δ,dp,close⟩:=Metric.continuousWithinAt_iff.mp (hf.1 z hz) (gap/2) (by linarith)
  let e:=min δ (gap/2)
  have ep : 0<e:=lt_min dp (by linarith)
  obtain ⟨N,big⟩:=exists_nat_gt (2/e)
  refine ⟨N,?_⟩
  intro n hn i hi hit live
  have nn : (N:ℝ)≤n:=by exact_mod_cast hn
  have bound : 2/((n:ℝ)+1)<e:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    have b:=(div_lt_iff₀ ep).mp big
    nlinarith only [b,mul_le_mul_of_nonneg_right nn ep.le,ep]
  obtain ⟨l,r⟩:=live_vertex_dist hf hi hit live
  have pm:=(mesh_value hf hi.le).1
  have db : dist (point n i) z<δ:=by
    rw [Real.dist_eq];exact (l.trans_lt bound).trans_le (min_le_left ..)
  have near:=close pm db
  rw [Real.dist_eq] at near
  have one : 1/((n:ℝ)+1)≤2/((n:ℝ)+1):=by gcongr <;> norm_num
  have far : |f (point n i)-z|<gap/2:=((r.trans one).trans_lt bound).trans_le (min_le_right ..)
  have tri:=abs_sub_le (f z) (f (point n i)) z
  rw [abs_sub_comm (f (point n i)) (f z)] at near
  change gap≤_ at tri
  linarith only [far,near,tri]

theorem quadratic_pruning {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:z∈Ioo (0:ℝ) (1/2))
    {a b c:ℤ} (lead:a≠0) (root:(a:ℝ)*z^2+(b:ℝ)*z+c=0) :
    ∃ N:ℕ,∀ n:ℕ,N≤n → ∀ i:ℕ,i<2^n → Located n i z → ¬Live (mesh n i):=by
  apply eventually_no_live hf ⟨hz.1.le,by linarith [hz.2]⟩
  exact fun fixed=>Quadratic.no_quadratic_lower_fixed hf hz fixed a b c lead root
#print axioms quadratic_pruning
end MinkowskiSeparation.CenterGrowth

import FibonacciFanBudget
import ExtremalOuterSigns
open private MinkowskiLocalSlopes.Mesh.Orbit.between MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

private theorem tube_room {t q u e:ℝ} (tall:2≤t) (qp:0<q) (allow:q^2*(t+1)*(t+2)*u≤1)
    (close:(t+4)*q^2*e<1):e+2*u < 1/(q^2*(t+1)):=by
  have a:e < 1/((t+4)*q^2):=(lt_div_iff₀ (by positivity)).mpr (by linarith only [close])
  have b:u ≤ 1/(q^2*(t+1)*(t+2)):=(le_div_iff₀ (by positivity)).mpr (by linarith only [allow])
  have c:1/((t+4)*q^2)+2*(1/(q^2*(t+1)*(t+2)))≤1/(q^2*(t+1)):=by
    field_simp
    nlinarith only [tall,mul_nonneg (sq_nonneg q) (sub_nonneg.mpr tall)]
  exact (add_lt_add_of_lt_of_le a (mul_le_mul_of_nonneg_left b (by norm_num))).trans_le c

theorem fixed_between_other_roots {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fx:f x=x) {p q:ℕ} (pos:0<p) (proper:p<q) (cop:p.Coprime q)
    (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:((fibonacciAge q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|<1):
    ∃ l u:ℝ,5/12≤l ∧ l<x ∧ x<u ∧ u≤3/7 ∧ f l=l ∧ f u=u:=by
  obtain ⟨n,j,fit,birth,denom⟩:=reduced_birth pos proper cop
  let N:=n+1
  let t:=fibonacciAge q
  let r:ℝ:=(p:ℝ)/q
  let U:ℝ:=1/2^(N+t)
  have up:0<U:=by dsimp[U];positivity
  have qp:0<(q:ℝ):=by exact_mod_cast pos.trans proper
  have t0:6≤t:=by dsimp only [t,fibonacciAge,ageFromBits];omega
  have depth:firstFibDepth q≤N:=denom ▸ first_depth_le _ _
  have budget:(q:ℝ)^2*((t:ℝ)+1)*(t+2)*U≤1:=by
    rw [show (q:ℝ)^2*((t:ℝ)+1)*(t+2)*U=q^2*(t+1)*(t+2)/2^(N+t) by dsimp[U];ring]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast fibonacci_allowance depth)
  have room:|x-r|+2*U<1/((q:ℝ)^2*(t+1)):=tube_room (by exact_mod_cast (show 2≤t by omega)) qp budget close
  have lo:5*q<12*p:=by
    have h:5*(q:ℝ)<12*p:=by have z:=(lt_div_iff₀ qp).mp win.1;linarith only [z]
    exact_mod_cast h
  have hi:7*p<3*q:=by
    have h:7*(p:ℝ)<3*q:=by have z:=(div_lt_iff₀ qp).mp win.2;linarith only [z]
    exact_mod_cast h
  have lo':5*(q:ℝ)+1≤12*p:=by exact_mod_cast (show 5*q+1≤12*p by omega)
  have hi':7*(p:ℝ)+1≤3*q:=by exact_mod_cast (show 7*p+1≤3*q by omega)
  have scale:12*(q:ℝ)≤q^2*(t+1):=by
    have a:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
    have b:(6:ℝ)≤t:=by exact_mod_cast t0
    have c:12≤(q:ℝ)*(t+1):=by nlinarith only [mul_le_mul a (by linarith : (6:ℝ)≤t+1) (by norm_num) (by positivity : 0≤(q:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right c qp.le]
  have inv:1/((q:ℝ)^2*(t+1))≤1/(12*q):=one_div_le_one_div_of_le (by positivity) scale
  have gl:1/(12*(q:ℝ))≤r-5/12:=by
    dsimp only [r];field_simp;linarith only [lo']
  have gr:1/(12*(q:ℝ))≤3/7-r:=by
    dsimp only [r];field_simp;linarith only [hi']
  have ab:=abs_le.mp (le_refl |x-r|)
  have sl:5/12<x-2*U:=by linarith only [room,inv,gl,ab.1]
  have sr:x+2*U<3/7:=by linarith only [room,inv,gr,ab.2]
  have center:point N (2*j+1)=r:=birth
  obtain ⟨sz,ld,rd⟩:=birth_neighbors fit denom
  have move (v:ℝ) (away:|v-x|≤2*U):|f v-f r|<U:=by
    have range:=abs_le.mp away
    have unit:v∈Icc (0:ℝ) 1:=⟨by linarith only [sl,range.1],by linarith only [sr,range.2]⟩
    have dist:|v-r|≤2*U+|x-r|:=(abs_sub_le v x r).trans (add_le_add away le_rfl)
    have small:|v-point N (2*j+1)|<1/((q:ℝ)^2*(t+1)):=by rw [center];linarith only [dist,room]
    have h:=strict_flat_near_vertex hf (n:=N) (i:=2*j) sz denom ld rd unit t small
    rw [center] at h
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have mid:=move x (by simpa using (by linarith only [up] : (0:ℝ)≤2*U))
  rw [fx] at mid
  have outer (v:ℝ) (hv:|v-x|=2*U):|f v-x|<2*U:=by
    have a:=move v hv.le
    have z:=abs_sub_le (f v) (f r) x
    rw [abs_sub_comm (f r) x] at z
    linarith only [z,mid,a]
  have la:=abs_lt.mp (outer (x-2*U) (by rw [show x-2*U-x= -(2*U) by ring,abs_neg,abs_of_nonneg (by positivity)]))
  have ra:=abs_lt.mp (outer (x+2*U) (by rw [show x+2*U-x=2*U by ring,abs_of_nonneg (by positivity)]))
  obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  obtain ⟨l,hl,fl⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num : (0:ℝ)≤5/12)
    (by linarith only [sr,up] : x-2*U≤1) sl.le left.le (by linarith only [la.1])
  obtain ⟨u,hu,fu⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith only [sl,up] : 0≤x+2*U)
    (by norm_num : (3/7:ℝ)≤1) sr.le (by linarith only [ra.2]) right.le
  exact ⟨l,u,hl.1,by linarith only [hl.2,up],by linarith only [hu.1,up],hu.2,fl,fu⟩

#print axioms fixed_between_other_roots
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan


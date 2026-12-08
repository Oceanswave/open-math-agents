import MeshFanFlatness
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem vertex_num (n i:ℕ):point n i=((vertex n i).1:ℝ)/(den n i):=rfl

theorem displaced_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (sz:i≤2^n)
    (ne:f (point n i)≠point n i):
    1 ≤ ((2:ℝ)^n*den n i)*|f (point n i)-point n i|:=by
  let a:=(vertex n i).1
  let b:=den n i
  have bp:0<b:=positive n i
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have M:0<(2:ℝ)^n:=by positivity
  have val:=(mesh_value hf sz).2
  have form:point n i=(a:ℝ)/b:=rfl
  rw [val,form] at ne ⊢
  have delta:(i:ℤ)*b-(2:ℤ)^n*a≠0:=by
    intro zero;apply ne;apply (div_eq_div_iff M.ne' B.ne').mpr
    rw [mul_comm (a:ℝ)];exact_mod_cast sub_eq_zero.mp zero
  have one:1≤|(i:ℤ)*b-(2:ℤ)^n*a|:=Int.add_one_le_iff.mpr (abs_pos.mpr delta)
  change 1≤((2:ℝ)^n*b)*|(i:ℝ)/2^n-(a:ℝ)/b|
  have eq:((2:ℝ)^n*b)*|(i:ℝ)/2^n-(a:ℝ)/b|=|(i:ℝ)*b-2^n*a|:=by
    calc
      _ = |((2:ℝ)^n*b)*((i:ℝ)/2^n-(a:ℝ)/b)|:=by rw [abs_mul,abs_of_pos (mul_pos M B)]
      _ = _:=by congr 1;field_simp <;> ring
  rw [eq];exact_mod_cast one

theorem attracts_close {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q)
    (ld:den n i≤q) (rd:den n (i+2)≤q) (nonfix:f (point n (i+1))≠point n (i+1))
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(q+1))):
    |f (point n (i+1))-x| < |f (point n (i+1))-point n (i+1)|:=by
  have flat:=flat_near_vertex hf fit center ld rd unit q close
  have gap:=displaced_vertex hf (n:=n) (i:=i+1) (by omega) nonfix
  rw [center] at gap
  rw [fx,pow_add,abs_sub_comm x] at flat
  have p:0<(2:ℝ)^n:=by positivity
  have grow:(q:ℝ)<(2:ℝ)^q:=by exact_mod_cast Nat.lt_two_pow_self
  have d:0 < |f (point n (i+1))-point n (i+1)|:=abs_pos.mpr (sub_ne_zero.mpr nonfix)
  by_contra! bad
  have same:=(mul_le_mul_of_nonneg_left bad (show 0≤(2:ℝ)^n*2^q by positivity)).trans flat
  nlinarith only [same,gap,mul_pos p (mul_pos (sub_pos.mpr grow) d)]

#print axioms attracts_close
end MinkowskiSeparation.MixedGrowth


import OneSidedBirthBound
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

private theorem scale_cap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q)
    (past:point (n+1) (2*i+1)≤x) (before:x≤point n (i+1)) (sign:f (point n i)≤point n i):
    (2:ℝ)^n≤2*(q:ℝ)^2:=by
  have qn:0<q:=center ▸ positive n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast qn
  let b:=den n i
  have bn:0<b:=positive n i
  have br:0<(b:ℝ):=by exact_mod_cast bn
  have M:0<(2:ℝ)^n:=by positivity
  have l:=mesh_value hf (n:=n) (i:=i) (by omega)
  have r:=mesh_value hf (n:=n) (i:=i+1) (by omega)
  have ub:=Orbit.increasing hf unit r.1 before
  rw [fx,r.2,Nat.cast_add,Nat.cast_one] at ub
  rw [l.2] at sign
  have w:=width (n+1) (2*i) (by rw [pow_succ];omega)
  change point (n+1) (2*i+1)-point (n+1) (2*i)=1/((den (n+1) (2*i):ℝ)*den (n+1) (2*i+1)) at w
  have even:point (n+1) (2*i)=point n i:=by unfold point;rw [even_vertex]
  rw [even,den_even,den_mid,center,Nat.cast_add] at w
  change point (n+1) (2*i+1)-point n i=1/((b:ℝ)*(b+q)) at w
  have bound:1/((b:ℝ)*(b+q))≤1/(2:ℝ)^n:=by
    rw [add_div] at ub
    linarith only [w,past,ub,sign]
  have size: (2:ℝ)^n≤(b:ℝ)*(b+q):=by have z:=(div_le_div_iff₀ (mul_pos br (add_pos br qr)) M).mp bound;simpa using z
  have le:(b:ℝ)≤q:=by exact_mod_cast ld
  exact size.trans (by nlinarith only [mul_le_mul_of_nonneg_right le (add_nonneg br.le qr.le),mul_le_mul_of_nonneg_left le qr.le])

theorem cubic_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    (nonfix:f (point n (i+1))≠point n (i+1))
    (left_:point n i<x → f (point n i)≤point n i)
    (weak:point n (i+1)<x → f (point n (i+1))≤point n (i+1)):
    1/(4*(q:ℝ)^3)≤|x-point n (i+1)|:=by
  by_contra! small
  let r:=point n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast (center ▸ positive n (i+1) : 0<q)
  have q1:1≤(q:ℝ):=by exact_mod_cast (center ▸ positive n (i+1) : 0<q)
  have threshold:1/(4*(q:ℝ)^3)≤1/((q:ℝ)^2*(q+1)):=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg (q:ℝ)),pow_pos qr 3]
  have ck:=small.trans_le threshold
  obtain ⟨_,l,past⟩:=left_window fit center ld ck
  have attract:=attracts_close hf unit fx fit center ld rd nonfix ck
  change |f r-x| < |f r-r| at attract
  by_cases lo:r<x
  · have fr:f r≤r:=weak lo
    rw [abs_of_nonpos (sub_nonpos.mpr (fr.trans lo.le)),abs_of_nonpos (sub_nonpos.mpr fr)] at attract
    linarith only [lo,attract]
  · have before:x≤r:=le_of_not_gt lo
    have cap:=scale_cap hf unit fx fit center ld past.le before (left_ (l.trans past))
    have ge:=Orbit.increasing hf unit (mesh_value hf (n:=n) (i:=i+1) (by omega)).1 before
    change f x≤f r at ge
    rw [fx] at ge
    have fr:f r<r:=by
      by_contra! large
      rw [abs_of_nonneg (sub_nonneg.mpr ge),abs_of_nonneg (sub_nonneg.mpr large)] at attract
      linarith only [attract,before]
    have gap:=displaced_vertex hf (n:=n) (i:=i+1) (by omega) nonfix
    rw [center] at gap
    change 1≤((2:ℝ)^n*q)*|f r-r| at gap
    rw [abs_of_nonpos (sub_nonpos.mpr fr.le)] at gap
    change |x-r|<_ at small
    rw [abs_of_nonpos (sub_nonpos.mpr before),lt_div_iff₀ (by positivity)] at small
    have enough: (2:ℝ)^n*q ≤ 4*(q:ℝ)^3:=by nlinarith only [mul_le_mul_of_nonneg_right cap qr.le,pow_pos qr 3]
    have w:=mul_le_mul_of_nonneg_right enough (sub_nonneg.mpr fr.le)
    have z:=mul_le_mul_of_nonneg_left (show r-f r≤r-x by linarith only [ge]) (show 0≤4*(q:ℝ)^3 by positivity)
    linarith only [small,gap,w,z]

#print axioms cubic_vertex
end MinkowskiSeparation.MixedGrowth


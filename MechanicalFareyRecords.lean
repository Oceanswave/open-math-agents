import MechanicalFactorDiscrepancy
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

theorem record_lattice {a b m n p q : ℤ} (det : a*n-b*m=1) :
    (n*p-b*q)*m+(a*q-m*p)*n=q ∧ (n*p-b*q)*a+(a*q-m*p)*b=p := by
  constructor
  · linear_combination q*det
  · linear_combination p*det

theorem record_coordinates {α : ℝ} {a b m n p q : ℤ} (det : a*n-b*m=1)
    (mp : 0 < m) (np : 0<n) (qp : 0<q) (upper : 0<(a:ℝ)-m*α) (lower : 0<(n:ℝ)*α-b)
    (improved : (0<(p:ℝ)-q*α ∧ (p:ℝ)-q*α<a-m*α) ∨
      (0<(q:ℝ)*α-p ∧ (q:ℝ)*α-p<n*α-b)) :
    1≤n*p-b*q ∧ 1≤a*q-m*p := by
  let u:=n*p-b*q
  let v:=a*q-m*p
  obtain ⟨dx,dy⟩:=record_lattice (p:=p) (q:=q) det
  change u*m+v*n=q at dx;change u*a+v*b=p at dy
  have rx:(u:ℝ)*m+v*n=q:=by exact_mod_cast dx
  have ry:(u:ℝ)*a+v*b=p:=by exact_mod_cast dy
  let A:ℝ:=a-m*α
  let B:ℝ:=n*α-b
  have id:(p:ℝ)-q*α=u*A-v*B:=by dsimp[A,B];linear_combination ry.symm - α*rx.symm
  have AP:0<A:=upper;have BP:0<B:=lower
  have notBoth:¬(u≤0 ∧ v≤0):=by
    rintro ⟨x,y⟩
    have z:=add_nonpos (mul_nonpos_of_nonpos_of_nonneg x mp.le) (mul_nonpos_of_nonpos_of_nonneg y np.le)
    omega
  change 1≤u ∧ 1≤v
  constructor
  · by_contra! h
    have uv:u≤0:=by omega
    have vp:1≤v:=by omega
    have ur:(u:ℝ)≤0:=by exact_mod_cast uv
    have vr:(1:ℝ)≤v:=by exact_mod_cast vp
    have z:u*A-v*B≤ -B:=by nlinarith only [mul_nonpos_of_nonpos_of_nonneg ur AP.le,mul_le_mul_of_nonneg_right vr BP.le]
    rcases improved with h|h
    · linarith only [h.1,id,z,BP]
    · change _ ∧ _<B at h;linarith only [h.2,id,z]
  · by_contra! h
    have vv:v≤0:=by omega
    have up:1≤u:=by omega
    have vr:(v:ℝ)≤0:=by exact_mod_cast vv
    have ur:(1:ℝ)≤u:=by exact_mod_cast up
    have z:A≤u*A-v*B:=by nlinarith only [mul_nonpos_of_nonpos_of_nonneg vr BP.le,mul_le_mul_of_nonneg_right ur AP.le]
    rcases improved with h|h
    · change _ ∧ _<A at h;linarith only [h.2,id,z]
    · linarith only [h.1,id,z,AP]

theorem first_improvement {α : ℝ} {a b m n p q : ℤ} (det : a*n-b*m=1)
    (mp : 0 < m) (np : 0<n) (qp : 0<q) (short : q≤ m+n)
    (upper : 0<(a:ℝ)-m*α) (lower : 0<(n:ℝ)*α-b)
    (improved : (0<(p:ℝ)-q*α ∧ (p:ℝ)-q*α<a-m*α) ∨
      (0<(q:ℝ)*α-p ∧ (q:ℝ)*α-p<n*α-b)) :
    q=m+n ∧ p=a+b := by
  obtain ⟨u,v⟩:=record_coordinates det mp np qp upper lower improved
  obtain ⟨dx,dy⟩:=record_lattice (p:=p) (q:=q) det
  have le1:=mul_le_mul_of_nonneg_right u mp.le
  have le2:=mul_le_mul_of_nonneg_right v np.le
  have eu:n*p-b*q=1:=by
    by_contra! h
    have g:=mul_lt_mul_of_pos_right (show 1<n*p-b*q by omega) mp
    linarith only [g,le2,dx,short]
  have ev:a*q-m*p=1:=by
    by_contra! h
    have g:=mul_lt_mul_of_pos_right (show 1<a*q-m*p by omega) np
    linarith only [g,le1,dx,short]
  rw [eu,ev,one_mul,one_mul] at dx dy
  exact ⟨dx.symm,dy.symm⟩

theorem mediant_improves {α : ℝ} {a b m n : ℤ}
    (upper : 0<(a:ℝ)-m*α) (lower : 0<(n:ℝ)*α-b) (irr : (a:ℝ)+b≠(m+n)*α) :
    (0<(a:ℝ)+b-(m+n)*α ∧ (a:ℝ)+b-(m+n)*α<a-m*α) ∨
    (0<((m:ℝ)+n)*α-(a+b) ∧ ((m:ℝ)+n)*α-(a+b)<n*α-b) := by
  rcases lt_or_gt_of_ne irr with h|h
  · right;constructor <;> linarith only [h,upper]
  · left;constructor <;> linarith only [h,lower]

#print axioms first_improvement
#print axioms mediant_improves
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


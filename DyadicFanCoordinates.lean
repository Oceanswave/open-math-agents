import DyadicExceptionalWitness
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def fanNeighbor (v w:Frac) (t:ℕ):Frac:=(v.1+t*w.1,v.2+t*w.2)

theorem fan_vertices (n i t:ℕ):let j:=2^t*(i+1)
    vertex (n+t) (j-1)=fanNeighbor (vertex n i) (vertex n (i+1)) t ∧
    vertex (n+t) j=vertex n (i+1) ∧
    vertex (n+t) (j+1)=fanNeighbor (vertex n (i+2)) (vertex n (i+1)) t:=by
  induction t with
  | zero=>simp [fanNeighbor]
  | succ t ih=>
    let j:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have id:2^(t+1)*(i+1)=2*j:=by dsimp [j];rw [pow_succ];ring
    change vertex (n+t) (j-1)=_ at l
    change vertex (n+t) j=_ at c
    change vertex (n+t) (j+1)=_ at r
    dsimp only
    rw [id,←Nat.add_assoc,show 2*j-1=2*(j-1)+1 by omega,odd_vertex,even_vertex,odd_vertex,
      show j-1+1=j by omega,l,c,r]
    simp [add,fanNeighbor,Nat.succ_mul] <;> omega

def dyadicFanTest (n i:ℕ):Prop:=
  let p:=i+1
  let Q:ℕ:=2^n
  let m:=2*n+3
  let v:=vertex n p
  let L:=fanNeighbor (vertex n i) v m
  let R:=fanNeighbor (vertex n (i+2)) v m
  p<Q ∧ p.Coprime Q ∧ 5*Q<12*p ∧ 7*p<3*Q ∧ L.1*Q<p*L.2 ∧ p*R.2<R.1*Q

instance (n i:ℕ):Decidable (dyadicFanTest n i):=by unfold dyadicFanTest;infer_instance

private theorem before_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):f x<(j:ℝ)/2^m ↔ x<point m j:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf dom unit no
    linarith only [value,h,le]
  · intro h
    have le:=(Orbit.increasing hf unit dom h.le).trans_eq value
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq))

private theorem after_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):(j:ℝ)/2^m<f x ↔ point m j<x:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf unit dom no
    linarith only [value,h,le]
  · intro h
    have le:=value ▸ Orbit.increasing hf dom unit h.le
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq.symm).symm)

theorem dyadic_fan_gap_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (inside:i+1<2^n) (t:ℕ):
    let p:=i+1
    let Q:ℕ:=2^n
    let r:ℝ:=(p:ℝ)/(Q:ℝ)
    let v:=vertex n p
    let l:=fanNeighbor (vertex n i) v t
    let u:=fanNeighbor (vertex n (i+2)) v t
    |f r-r|<1/(2:ℝ)^(n+t) ↔ l.1*Q<p*l.2 ∧ p*u.2<u.1*Q:=by
  let p:=i+1
  let Q:ℕ:=2^n
  let m:=n+t
  let j:=2^t*p
  let r:ℝ:=(p:ℝ)/(Q:ℝ)
  have Qp:0<(Q:ℝ):=by dsimp [Q];positivity
  have P:0 < (2:ℝ)^m:=by positivity
  have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [p];omega)
  have jfit:j+1≤2^m:=by
    have cap:=Nat.mul_le_mul_left (2^t) (show p+1≤2^n from inside)
    change 2^t*p+1≤2^(n+t)
    rw [pow_add 2 n t,Nat.mul_comm (2^n)]
    rw [Nat.mul_add,Nat.mul_one] at cap
    have T:=Nat.two_pow_pos t
    omega
  have unit:r∈Icc (0:ℝ) 1:=⟨by dsimp [r];positivity,(div_le_one Qp).mpr (by exact_mod_cast inside.le)⟩
  have center:(j:ℝ)/2^m=r:=by
    change ((2^t*p:ℕ):ℝ)/2^(n+t)=(p:ℝ)/(2^n:ℕ)
    push_cast;rw [pow_add (2:ℝ) n t];field_simp
  have lo:((j-1:ℕ):ℝ)/2^m=r-1/2^m:=by rw [←center,Nat.cast_sub jp,Nat.cast_one,sub_div]
  have hi:((j+1:ℕ):ℝ)/2^m=r+1/2^m:=by rw [←center,Nat.cast_add,Nat.cast_one,add_div]
  obtain ⟨vl,_,vr⟩:=fan_vertices n i t
  change vertex m (j-1)=_ at vl
  change vertex m (j+1)=_ at vr
  have Lp:0<((vertex m (j-1)).2:ℝ):=by exact_mod_cast positive m (j-1)
  have Rp:0<((vertex m (j+1)).2:ℝ):=by exact_mod_cast positive m (j+1)
  have hg:|f r-r|<1/(2:ℝ)^m ↔ ((j-1:ℕ):ℝ)/2^m<f r ∧ f r<((j+1:ℕ):ℝ)/2^m:=by
    rw [abs_lt,lo,hi];constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  change |f r-r|<1/(2:ℝ)^m ↔ _
  rw [hg,after_mesh_iff hf unit (show j-1≤2^m by omega),before_mesh_iff hf unit jfit]
  unfold point
  rw [div_lt_div_iff₀ Lp Qp,div_lt_div_iff₀ Qp Rp,vl,vr]
  exact_mod_cast Iff.rfl

theorem dyadic_fan_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (inside:i+1<2^n):
    let p:=i+1
    let Q:ℕ:=2^n
    let t:=2*n+3
    let r:ℝ:=(p:ℝ)/(Q:ℝ)
    let v:=vertex n p
    let l:=fanNeighbor (vertex n i) v t
    let u:=fanNeighbor (vertex n (i+2)) v t
    |f r-r|<1/(8*(Q:ℝ)^3) ↔ l.1*Q<p*l.2 ∧ p*u.2<u.1*Q:=by
  have scale:(2:ℝ)^(n+(2*n+3))=8*((2^n:ℕ):ℝ)^3:=by
    push_cast;rw [show n+(2*n+3)=n*3+3 by omega,pow_add,pow_mul];norm_num;ring
  simpa only [scale] using dyadic_fan_gap_at hf inside (2*n+3)

#print axioms fan_vertices
#print axioms dyadic_fan_gap
end MinkowskiSeparation.MixedGrowth


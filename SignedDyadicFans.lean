import IntegerDyadicFans
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def fanResidual (n i:ℕ):ℤ:=(i+1:ℕ)*(den n (i+1):ℤ)-(2:ℤ)^n*(vertex n (i+1)).1

private theorem signed_strip {a b u v c d j Q t:ℤ} (vp:0<v) (left:b*u-a*v=1) (right:v*c-u*d=1):
    (a+t*u)*Q<j*(b+t*v) ∧ j*(d+t*v)<(c+t*u)*Q ↔
    -Q<(b+t*v)*(j*v-Q*u) ∧ (d+t*v)*(j*v-Q*u)<Q:=by
  have l:(j*(b+t*v)-(a+t*u)*Q)*v=Q+(b+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) left]
  have r:((c+t*u)*Q-j*(d+t*v))*v=Q-(d+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) right]
  constructor
  · rintro ⟨lo,hi⟩
    have A:=mul_pos (sub_pos.mpr lo) vp
    have B:=mul_pos (sub_pos.mpr hi) vp
    rw [l] at A;rw [r] at B;omega
  · rintro ⟨lo,hi⟩
    have A:0<(j*(b+t*v)-(a+t*u)*Q)*v:=by rw [l];omega
    have B:0<((c+t*u)*Q-j*(d+t*v))*v:=by rw [r];omega
    exact ⟨sub_pos.mp (pos_of_mul_pos_left A vp.le),sub_pos.mp (pos_of_mul_pos_left B vp.le)⟩

theorem signed_fan_iff {n i:ℕ} (fit:i+1<2^n) (cop:(i+1).Coprime (2^n))
    (lo:5*2^n<12*(i+1)) (hi:7*(i+1)<3*2^n):
    dyadicFanTest n i ↔
      -(2:ℤ)^n<(den n i+(2*(n:ℤ)+3)*den n (i+1))*fanResidual n i ∧
      (den n (i+2)+(2*(n:ℤ)+3)*den n (i+1))*fanResidual n i<(2:ℤ)^n:=by
  let b:=vertex n i
  let v:=vertex n (i+1)
  let d:=vertex n (i+2)
  have L:(b.2:ℤ)*v.1-b.1*v.2=1:=by
    have h:(b.2:ℤ)*v.1=b.1*v.2+1:=by exact_mod_cast oriented n i (by omega)
    omega
  have R:(v.2:ℤ)*d.1-v.1*d.2=1:=by
    have h:(v.2:ℤ)*d.1=v.1*d.2+1:=by exact_mod_cast oriented n (i+1) fit
    omega
  have vp:0<(v.2:ℤ):=by exact_mod_cast positive n (i+1)
  have crit:=signed_strip (j:=((i+1:ℕ):ℤ)) (Q:=(2:ℤ)^n) (t:=2*(n:ℤ)+3) vp L R
  let lower:=fanNeighbor b v (2*n+3)
  let upper:=fanNeighbor d v (2*n+3)
  apply Iff.trans (b:=lower.1*2^n<(i+1)*lower.2 ∧ (i+1)*upper.2<upper.1*2^n)
    ⟨fun w=>w.2.2.2.2,fun w=>⟨fit,cop,lo,hi,w⟩⟩
  dsimp only [lower,upper,fanNeighbor,b,v,d]
  unfold fanResidual den
  dsimp only [b,v,d] at crit
  exact_mod_cast crit

theorem small_residual_suffices {n j:ℕ} (sz:j<2^n)
    (cop:(2*j+1).Coprime (2^(n+1))) (lo:5*2^(n+1)<12*(2*j+1)) (hi:7*(2*j+1)<3*2^(n+1))
    (small:(2*((n+1:ℕ):ℤ)+4)*(den (n+1) (2*j+1):ℤ)*|fanResidual (n+1) (2*j)|<(2:ℤ)^(n+1)):
    dyadicFanTest (n+1) (2*j):=by
  have fit:2*j+1<2^(n+1):=by rw [pow_succ];omega
  obtain ⟨_,l,r⟩:=birth_neighbors sz (q:=den (n+1) (2*j+1)) rfl
  have bound {d:ℕ} (cap:d≤den (n+1) (2*j+1)):
      |((d:ℤ)+(2*((n+1:ℕ):ℤ)+3)*den (n+1) (2*j+1))*fanResidual (n+1) (2*j)|<(2:ℤ)^(n+1):=by
    have h:(d:ℤ)≤den (n+1) (2*j+1):=by exact_mod_cast cap
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℤ)+(2*((n+1:ℕ):ℤ)+3)*den (n+1) (2*j+1))]
    apply lt_of_le_of_lt _ small
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  exact (signed_fan_iff fit cop lo hi).mpr ⟨(abs_lt.mp (bound l)).1,(abs_lt.mp (bound r)).2⟩

#print axioms signed_fan_iff
#print axioms small_residual_suffices
end MinkowskiSeparation.MixedGrowth


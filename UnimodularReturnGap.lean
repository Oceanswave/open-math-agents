import Mathlib
namespace MinkowskiSeparation.ReturnGap

/-- Bounds for the four bilinear expansion ratios at the extreme past and future eigenrays. -/
theorem four_rates {A B h:ℝ} (a:3 ≤ A) (b:3 ≤ B) (hp:0 < h)
    (comm:h*((A-1/A)*(B-1/B)+h)=1):
    let K:=A*B
    let τ:=K+1/K+h
    let U:=K+max (A/(A-1/A)) (B/(B-1/B))*h
    K ≤ U ∧ U < τ ∧ τ^2 < K^2+8:=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  let K:=A*B
  have kp:0 < K:=mul_pos ap bp
  have k9:9 ≤ K:=by dsimp [K];nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),a,b]
  have floor_ (x:ℝ) (big:3 ≤ x): (8/9:ℝ)*x ≤ x-1/x:=by
    have pos:0 < x:=by linarith
    have tiny:1/x ≤ x/9:=(div_le_iff₀ pos).mpr (by nlinarith only [sq_nonneg (x-3),big])
    linarith
  have pa:0 < A-1/A:=by linarith [floor_ A a]
  have pb:0 < B-1/B:=by linarith [floor_ B b]
  have D:((8/9:ℝ)*A)*((8/9:ℝ)*B) ≤ (A-1/A)*(B-1/B):=mul_le_mul (floor_ A a) (floor_ B b) (by positivity) pa.le
  have hk:h*K < 3/2:=by
    have d:=mul_le_mul_of_nonneg_left D hp.le
    dsimp [K];nlinarith only [d,comm,sq_pos_of_pos hp]
  have q (x:ℝ) (big:3 ≤ x):x/(x-1/x) ≤ 9/8:=by
    have p:=floor_ x big
    apply (div_le_iff₀ (by linarith : 0 < x-1/x)).mpr;linarith
  have hsmall:h < (3/2)/K:=(lt_div_iff₀ kp).mpr hk
  have frac:1/K ≤ 1/9:=(one_div_le_one_div_of_le (by norm_num) k9)
  have hs:h < 1/6:=by
    apply hsmall.trans_le
    apply (div_le_iff₀ kp).mpr;linarith only [k9]
  have total:0 < 1/K+h:=by positivity
  have total1:1/K+h < 1:=by linarith
  have sq:(1/K+h)^2 < 1:=by nlinarith only [mul_pos total (sub_pos.mpr total1),total1]
  have kdiv:K*(1/K)=1:=by field_simp
  have bound:=max_le (q A a) (q B b)
  have ax:0 < A/(A-1/A):=div_pos ap pa
  have up:0 ≤ max (A/(A-1/A)) (B/(B-1/B)):=(le_max_left ..).trans' ax.le
  change K ≤ K+_*h ∧ K+_*h < K+1/K+h ∧ (K+1/K+h)^2 < K^2+8
  refine ⟨by linarith only [mul_nonneg up hp.le],?_,?_⟩
  · have mh:=mul_le_mul_of_nonneg_right bound hp.le
    have s:h/8 < 1/K:=(lt_div_iff₀ kp).mpr (by nlinarith only [hk])
    linarith only [mh,s]
  · nlinarith only [hk,sq,kdiv]

/-- The square of the trace cannot occupy the eight-integer ambiguity interval. -/
theorem trace_gap (τ L:ℕ) (big:6 ≤ L) (parity:τ%2=1-L%2):
    τ^2 < 2^L ∨ 2^L+8 ≤ τ^2:=by
  by_contra! bad
  rcases Nat.mod_two_eq_zero_or_one L with even|odd
  · let m:=L/2
    have eq:L=m+m:=by dsimp [m];omega
    let k:=2^m
    have pow:2^L=k^2:=by change 2^L=(2^m)^2;rw [eq,pow_add,pow_two]
    have m3:3 ≤ m:=by dsimp [m];omega
    have k8:8 ≤ k:=Nat.pow_le_pow_right (by decide : 0 < 2) m3
    have pk:k%2=0:=by
      change 2^m%2=0
      have hm:m=m-1+1:=by omega
      conv_lhs=>arg 1;rw [hm,pow_succ]
      simp
    have ne:τ≠k:=by intro h;rw [h,pk,even] at parity;omega
    rw [pow] at bad
    have lt:k < τ:=by
      by_contra! h
      have less:τ < k:=lt_of_le_of_ne h ne
      have bad_:=Nat.pow_lt_pow_left less (by decide : 2≠0)
      exact (not_lt_of_ge bad.1) bad_
    have lower: (k+1)^2 ≤ τ^2:=Nat.pow_le_pow_left (by omega) 2
    nlinarith only [lower,bad.2,k8]
  · have evenT:τ%2=0:=by omega
    let r:=τ/2
    have eq:τ=2*r:=by dsimp [r];omega
    let m:=L-2
    have l:L=m+2:=by dsimp [m];omega
    have p:2^L=4*2^m:=by rw [l,pow_add];ring
    have rpow:τ^2=4*r^2:=by rw [eq];ring
    rw [p,rpow] at bad
    have either:r^2=2^m ∨ r^2=2^m+1:=by omega
    have m4:4 ≤ m:=by dsimp [m];omega
    have mOdd:m%2=1:=by dsimp [m];omega
    rcases either with same|next
    · have h:=congrArg (fun k:ℕ=>padicValNat 2 k) same
      letI : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
      change padicValNat 2 (r^2)=padicValNat 2 (2^m) at h
      rw [padicValNat.pow,padicValNat.prime_pow] at h
      omega
    · have large:16 ≤ 2^m:=Nat.pow_le_pow_right (by decide : 0 < 2) m4
      have r3:3 < r:=by nlinarith only [next,large]
      have prod:(r-1)*(r+1)=2^m:=by
        have rpos:r-1+1=r:=by omega
        nlinarith only [next,rpos,congrArg (fun k:ℕ=>k*(r+1)) rpos]
      have A:r-1 ∣ 2^m:=⟨r+1,prod.symm⟩
      have B:r+1 ∣ 2^m:=⟨r-1,by rw [Nat.mul_comm,prod]⟩
      obtain ⟨i,_,ai⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp A
      obtain ⟨j,_,bj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp B
      have ij:i < j:=by by_contra! h;have v:=Nat.pow_le_pow_right (by decide : 0 < 2) h;omega
      have more:2^i*2 ≤ 2^j:=by rw [←pow_succ];exact Nat.pow_le_pow_right (by decide) ij
      omega

#print axioms four_rates
#print axioms trace_gap
end MinkowskiSeparation.ReturnGap

import CenteredWordBounds
import ArithmeticOrbitRate
open private MinkowskiLocalSlopes.Mesh.Orbit.fib_rate from ArithmeticOrbitRate
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh
/-- A rational in the dyadic cell must also belong to the Farey cell if its denominator
times each endpoint denominator is smaller than the dyadic scale. -/
theorem enters {a b c d i M p q:ℕ}
    (left:a*M≤(i+1)*b) (right:i*d≤M*c)
    (ql:i*q≤M*p) (qr:M*p≤(i+1)*q) (smL:b*q<M) (smR:d*q<M) :
    a*q≤b*p ∧ p*d≤c*q:=by
  constructor
  · by_contra! bad
    have gap : b*p+1≤a*q:=bad
    nlinarith only [Nat.mul_le_mul_right q left,Nat.mul_le_mul_right b ql,Nat.mul_le_mul_right M gap,smL]
  · by_contra! bad
    have gap : c*q+1≤p*d:=bad
    nlinarith only [Nat.mul_le_mul_right q right,Nat.mul_le_mul_right d qr,Nat.mul_le_mul_right M gap,smR]

theorem closed_den {a b c d p q:ℕ} (det:b*c=a*d+1) (qp:0<q)
    (lo:a*q≤b*p) (hi:p*d≤c*q) : min b d≤q:=by
  let u:=b*p-a*q
  let v:=c*q-p*d
  have eu : a*q+u=b*p:=by dsimp [u];omega
  have ev : p*d+v=c*q:=by dsimp [v];omega
  have sum : b*v+d*u=q:=by
    nlinarith only [congrArg (·*q) det,congrArg (d*·) eu,congrArg (b*·) ev]
  by_cases vz:v=0
  · rw [vz,Nat.mul_zero,Nat.zero_add] at sum
    have up : 1≤u:=by
      by_contra! h
      have zz : u=0:=by omega
      rw [zz,Nat.mul_zero] at sum
      omega
    exact (min_le_right ..).trans (sum ▸ (by simpa using Nat.mul_le_mul_left d up))
  · have vp : 1≤v:=by omega
    have bnd:=Nat.mul_le_mul_left b vp
    simp only [Nat.mul_one] at bnd
    exact (min_le_left ..).trans (by omega)

theorem fib_small {q e n:ℕ} (height:q<2^e) (late:10*e+3≤3*n) :
    q*Nat.fib (n+2)<2^n:=by
  have fp:0<Nat.fib (n+2):=Nat.fib_pos.mpr (by omega)
  have first:=Nat.mul_lt_mul_of_pos_right height fp
  have bound : (2^e*Nat.fib (n+2))^10 ≤ (2^n)^10:=by
    rw [mul_pow,←pow_mul,←pow_mul]
    calc
      _ ≤ (2:ℕ)^(e*10)*2^(7*n+3):=Nat.mul_le_mul_left _ (MinkowskiLocalSlopes.Mesh.Orbit.fib_rate n)
      _ = 2^(e*10+(7*n+3)):= (pow_add ..).symm
      _ ≤ 2^(n*10):=Nat.pow_le_pow_right (by decide) (by omega)
  have base : 2^e*Nat.fib (n+2)≤2^n:=by
    by_contra! bad
    exact (not_lt_of_ge bound) (Nat.pow_lt_pow_left bad (by decide))
  exact first.trans_le base

theorem rational_shadow {n i p q:ℕ} (hi:i<2^n) (qp:0<q)
    (left:(mesh n i).a*2^n≤(i+1)*(mesh n i).b) (right:i*(mesh n i).d≤2^n*(mesh n i).c)
    (ql:i*q≤2^n*p) (qr:2^n*p≤(i+1)*q) (small:q*Nat.fib (n+2)<2^n) :
    min (mesh n i).b (mesh n i).d≤q:=by
  obtain ⟨b,d,_⟩:=Orbit.fib_mesh n i
  have lows : (mesh n i).b*q<2^n:=(Nat.mul_le_mul_right _ b).trans_lt (by simpa [Nat.mul_comm] using small)
  have upps : (mesh n i).d*q<2^n:=(Nat.mul_le_mul_right _ d).trans_lt (by simpa [Nat.mul_comm] using small)
  obtain ⟨h,k⟩:=enters left right ql qr lows upps
  exact closed_den (oriented n i hi) qp h k
#print axioms rational_shadow
end MinkowskiSeparation.Shadow


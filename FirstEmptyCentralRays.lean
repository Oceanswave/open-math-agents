import SignedRayLifetime
import ArithmeticReversal
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def linearStop (M A q v:ℕ):ℕ:=if v≤M/A then (M/A-v)/q+1 else 0
def binaryStop (q A:ℕ):ℕ:=if A≤q then Nat.log 2 (q/A)+1 else 0

theorem before_linear {M A q v k:ℕ} (ap:0<A) (qp:0<q):
    k<linearStop M A q v ↔ A*(v+k*q)≤M:=by
  rw [mul_comm A,←Nat.le_div_iff_mul_le ap]
  unfold linearStop
  split
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le qp];omega
  · omega

theorem before_binary {q A k:ℕ} (ap:0<A):k<binaryStop q A ↔ A*2^k≤q:=by
  rw [mul_comm A,←Nat.le_div_iff_mul_le ap]
  unfold binaryStop
  split
  · rename_i small
    rw [Nat.lt_succ_iff,Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.div_pos small ap).ne']
  · rename_i gt
    rw [Nat.div_eq_of_lt (by omega)]
    have P:=Nat.two_pow_pos k
    omega

def rayStops (m i:ℕ):ℕ×ℕ:=
  let j:=i+1;let D:=rayDet m j;let A:=D.natAbs;let q:=(vertex m j).2
  if 0<D then (linearStop (2^m) A q (vertex m i).2,binaryStop q A)
  else (binaryStop q A,linearStop (2^m) A q (vertex m (i+2)).2)

theorem first_empty_rays {m i:ℕ} (fit:i+1<2^m) (nz:rayDet m (i+1)≠0) (k:ℕ):
    let J:=2^k*(i+1);let stops:=rayStops m i
    ((fineOverlap (m+k) (J-1)).Nonempty ↔ k<stops.1) ∧
    ((fineOverlap (m+k) J).Nonempty ↔ k<stops.2):=by
  dsimp only
  let D:=rayDet m (i+1)
  let A:=D.natAbs
  let q:ℕ:=(vertex m (i+1)).2
  have qp:0<q:=positive _ _
  have ap:0<A:=Int.natAbs_pos.mpr nz
  obtain ⟨L,R⟩:=signed_ray_law fit k
  rw [L,R]
  by_cases pos:0<D
  · have cast:(A:ℤ)=D:=by rw [show (A:ℤ)=|D| from Int.natCast_natAbs D,abs_of_pos pos]
    simp only [rayStops,show 0<rayDet m (i+1) from pos,if_true]
    rw [before_linear ap qp,before_binary ap]
    have neg: -D≤0:=by omega
    constructor
    · have auto:(-D)*2^k≤q:=(mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
      change (D*_≤_ ∧ (-D)*_≤_) ↔ _
      rw [and_iff_left auto,←cast]
      exact_mod_cast Iff.rfl
    · have auto:(-D)*((vertex m (i+2)).2+k*(q:ℤ))≤2^m:=(mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
      change ((-D)*_≤_ ∧ D*_≤_) ↔ _
      rw [and_iff_right auto,←cast]
      exact_mod_cast Iff.rfl
  · have neg:D<0:=by have ne:D≠0:=nz;omega
    have cast:(A:ℤ)= -D:=by rw [show (A:ℤ)=|D| from Int.natCast_natAbs D,abs_of_neg neg]
    simp only [rayStops,show ¬0<rayDet m (i+1) from pos,if_false]
    rw [before_binary ap,before_linear ap qp]
    constructor
    · have auto:D*((vertex m i).2+k*(q:ℤ))≤2^m:=(mul_nonpos_of_nonpos_of_nonneg neg.le (by positivity)).trans (by positivity)
      change (D*_≤_ ∧ (-D)*_≤_) ↔ _
      rw [and_iff_right auto,←cast]
      exact_mod_cast Iff.rfl
    · have auto:D*2^k≤q:=(mul_nonpos_of_nonpos_of_nonneg neg.le (by positivity)).trans (by positivity)
      change ((-D)*_≤_ ∧ D*_≤_) ↔ _
      rw [and_iff_left auto,←cast]
      exact_mod_cast Iff.rfl

theorem candidate_ray_nonzero {n i:ℕ} (cand:splitCandidate n i):rayDet (n+1) (2*i+1)≠0:=by
  have fit:2*i+1≤2^(n+1):=by have h:=cand.1;rw [pow_succ];omega
  have small:=cand.2.1
  have big:=cand.2.2.1
  let u:=vertex n i;let v:=vertex n (i+1)
  change 5*(u.2+v.2)<12*(u.1+v.1) at small
  change 7*(u.1+v.1)<3*(u.2+v.2) at big
  have lo:0<(vertex (n+1) (2*i+1)).1:=by rw [odd_vertex];change 0<u.1+v.1;omega
  have hi:2*(vertex (n+1) (2*i+1)).1<(vertex (n+1) (2*i+1)).2:=by rw [odd_vertex];change 2*(u.1+v.1)<u.2+v.2;omega
  have different:=MixedGrowth.Chords.nonzero_vertex fit lo hi
  unfold rayDet
  intro eq;apply different;exact_mod_cast (sub_eq_zero.mp eq).symm
#print axioms first_empty_rays
#print axioms candidate_ray_nonzero
end MinkowskiSeparation.LevelTest


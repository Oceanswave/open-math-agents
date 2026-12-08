import ReversedBirthPrecision
import BlockGain
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

theorem mediant_floor {a b c d p q:ℕ} (det:b*c=a*d+1) (left:a*q<b*p) (right:p*d<c*q):b+d≤q:=by
  have L:=Nat.mul_le_mul_left d (show a*q+1≤b*p from left)
  have R:=Nat.mul_le_mul_left b (show p*d+1≤c*q from right)
  nlinarith only [L,R,congrArg (·*q) det]

theorem dyadic_inside_reversal {n i p q:ℕ} (rev:reversedEdge n i) (qp:0<q)
    (left:i*q≤2^n*p) (right:2^n*p≤(i+1)*q):
    (mesh n i).b+(mesh n i).d≤q:=by
  let v:=mesh n i
  let M:=2^n
  have mp:0<M:=Nat.two_pow_pos n
  have A:M*v.a < i*v.b:=rev.2.2.2.1
  have B:(i+1)*v.d < M*v.c:=rev.2.2.2.2
  change i*q≤M*p at left
  change M*p≤(i+1)*q at right
  apply mediant_floor (p:=p) (oriented n i rev.1)
  · change v.a*q < v.b*p
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    nlinarith only [Nat.mul_lt_mul_of_pos_right A qp,Nat.mul_le_mul_right v.b left]
  · change p*v.d < v.c*q
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    nlinarith only [Nat.mul_lt_mul_of_pos_right B qp,Nat.mul_le_mul_right v.d right]

def repeatedIndex (B t i:ℕ):ℕ→ℕ
  | 0=>i
  | s+1=>repeatedIndex B t i s*B+t

theorem periodic_numerator (B t i s:ℕ) (bp:0<B) :
    B^s*(i*(B-1)+t)=repeatedIndex B t i s*(B-1)+t:=by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    rw [pow_succ,repeatedIndex]
    have diff:B-1+1=B:=by omega
    nlinarith only [congrArg (·*B) ih,congrArg (t*·) diff]

theorem repeated_rational (n i k t s:ℕ) (fit:t<2^k) :
    let B:=2^k
    let p:=i*(B-1)+t
    let q:=2^n*(B-1)
    let j:=repeatedIndex B t i s
    j*q≤2^(n+k*s)*p ∧ 2^(n+k*s)*p≤(j+1)*q := by
  let B:=2^k
  have bp:0<B:=Nat.two_pow_pos k
  have h:=periodic_numerator B t i s bp
  change _ ≤ 2^(n+k*s)*_ ∧ 2^(n+k*s)*_≤_
  rw [pow_add,pow_mul]
  change _≤2^n*B^s*_ ∧ 2^n*B^s*_≤_
  rw [Nat.mul_assoc (2^n),h]
  have u:t≤B-1:=by dsimp [B];omega
  constructor
  · nlinarith only [Nat.zero_le (2^n*t)]
  · nlinarith only [Nat.mul_le_mul_left (2^n) u]

theorem repeated_farey_floor {n i k t s:ℕ} (K:0<k) (fit:t<2^k)
    (rev:reversedEdge (n+k*s) (repeatedIndex (2^k) t i s)):
    let v:=mesh (n+k*s) (repeatedIndex (2^k) t i s)
    v.b+v.d≤2^n*(2^k-1):=by
  obtain ⟨l,r⟩:=repeated_rational n i k t s fit
  have big:1<(2:ℕ)^k:=Nat.one_lt_two_pow K.ne'
  exact dyadic_inside_reversal rev (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) l r

#print axioms mediant_floor
#print axioms dyadic_inside_reversal
#print axioms periodic_numerator
#print axioms repeated_farey_floor
end MinkowskiSeparation.MixedGrowth.Chords


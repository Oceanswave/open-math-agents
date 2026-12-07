import RationalShadow
import LiveFareyPaths
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
/-- Append the same m-bit word w to the binary pref I, t times. -/
def append (m w I:ℕ) : ℕ→ℕ
  | 0=>I
  | t+1=>append m w I t*2^m+w

theorem append_lt {n m w I:ℕ} (pref:I < 2^n) (word:w < 2^m) (t:ℕ) :
    append m w I t < 2^(n+t*m):=by
  induction t with
  | zero=>simpa [append] using pref
  | succ t ih=>
    rw [append,Nat.succ_mul,←Nat.add_assoc,pow_add]
    have h:=Nat.mul_le_mul_right (2^m) (show append m w I t+1 ≤ 2^(n+t*m) by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega

private theorem positive_sum {w:Word} (h:Positive w) (s:Box) :
    s.b+s.d ≤ (w.act s).b ∧ s.b+s.d ≤ (w.act s).d:=by
  obtain ⟨a,b,c,d⟩:=h
  have A:=Nat.mul_le_mul_left s.b a
  have B:=Nat.mul_le_mul_left s.d b
  have C:=Nat.mul_le_mul_left s.b c
  have D:=Nat.mul_le_mul_left s.d d
  change s.b+s.d ≤ s.b*w.a+s.d*w.b ∧ s.b+s.d ≤ s.b*w.c+s.d*w.d
  simp only [Nat.mul_one] at A B C D
  omega

theorem append_den {n m w I:ℕ} (word:w < 2^m) (mixed:Positive (short m w)) (t:ℕ) :
    2^t  ≤  min (mesh (n+t*m) (append m w I t)).b (mesh (n+t*m) (append m w I t)).d:=by
  induction t with
  | zero=>
    simp only [Nat.zero_mul,Nat.add_zero,append,pow_zero,le_min_iff]
    exact ⟨positive n I,positive n (I+1)⟩
  | succ t ih=>
    rw [Nat.succ_mul,←Nat.add_assoc,append,mesh_word _ _ _ _ word,pow_succ]
    obtain ⟨b,d⟩:=le_min_iff.mp ih
    obtain ⟨x,y⟩:=positive_sum mixed (mesh (n+t*m) (append m w I t))
    apply le_min  <;> omega

theorem append_identity {n m w I:ℕ} (t:ℕ) :
    2^(n+t*m)*(I*(2^m-1)+w)=append m w I t*(2^n*(2^m-1))+w*2^n:=by
  have p : 0 < (2:ℕ)^m:=by positivity
  have e : 2^m-1+1=2^m:=by omega
  induction t with
  | zero=>simp [append];ring
  | succ t ih=>
    rw [Nat.succ_mul,←Nat.add_assoc,pow_add,append]
    nlinarith only [congrArg (·*(2^m:ℕ)) ih,congrArg (·*(w*2^n)) e]

/-- A positive Farey word (one containing both binary digits) cannot repeat beyond
these explicit bounds after an arbitrary prefix in a surviving cell. -/
theorem no_mixed_repeat {n m w I t:ℕ} (pref:I < 2^n) (word:w < 2^m) (len:0 < m)
    (mixed:Positive (short m w)) (many:n+m ≤ t) (late:10*(n+m)+3 ≤ 3*(n+t*m)) :
    ¬ Live (mesh (n+t*m) (append m w I t)):=by
  rintro ⟨_,left,right⟩
  let q:=2^n*(2^m-1)
  let p:=I*(2^m-1)+w
  have one : 1 < (2:ℕ)^m:=Nat.one_lt_pow (by omega) (by decide)
  have de : 2^m-1+1=2^m:=by omega
  have qp : 0 < q:=Nat.mul_pos (by positivity) (by omega)
  have height : q < 2^(n+m):=by
    dsimp [q];rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have idn:=append_identity (n:=n) (m:=m) (w:=w) (I:=I) t
  change 2^(n+t*m)*p=append m w I t*q+w*2^n at idn
  have rem : w*2^n ≤ q:=by
    dsimp [q];rw [Nat.mul_comm (2^n)];exact Nat.mul_le_mul_right _ (by omega)
  have lo:append m w I t*q ≤ 2^(n+t*m)*p:=by omega
  have up:2^(n+t*m)*p ≤ (append m w I t+1)*q:=by rw [Nat.add_mul,Nat.one_mul];omega
  have bound:=rational_shadow (append_lt pref word t) qp left (by simpa [mesh,Nat.mul_comm] using right) lo up (fib_small height late)
  have large:=append_den (n:=n) (I:=I) word mixed t
  exact (not_lt_of_ge (large.trans bound)) (height.trans_le (Nat.pow_le_pow_right (by decide) many))
#print axioms no_mixed_repeat
end MinkowskiSeparation.Shadow


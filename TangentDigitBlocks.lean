import FareySupportingChord
namespace MinkowskiSeparation.MixedGrowth.Chords

def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0

theorem block_lt (s:ℕ→Bool) (m n:ℕ):block s m n < 2^n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [block,pow_succ];split <;> omega

theorem block_append (s:ℕ→Bool) (m n h:ℕ):
    block s m (n+h)=2^h*block s m n+block s (m+n) h:=by
  induction h with
  | zero=>simp [block]
  | succ h ih=>
    rw [←Nat.add_assoc,block,block.eq_2 s (m+n),ih,pow_succ,←Nat.add_assoc]
    ring

theorem block_address {x:ℝ} (xp:0≤x) (m n:ℕ):
    address x (m+n)=2^n*address x m+block (bit x) m n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [←Nat.add_assoc,address_succ xp,block,ih,pow_succ];ring

theorem block_prefix_bounds {s:ℕ→Bool} {m n h j:ℕ} (prefix_:block s m n=j):
    2^h*j≤block s m (n+h) ∧ block s m (n+h) < 2^h*(j+1):=by
  rw [block_append,prefix_,Nat.mul_succ]
  have sz:=block_lt s (m+n) h
  omega

#print axioms block_address
#print axioms block_prefix_bounds
end MinkowskiSeparation.MixedGrowth.Chords


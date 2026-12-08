import RunLengthArea
namespace MinkowskiSeparation.MixedGrowth

theorem run_pair_limits {r s:ℕ}
    (H:2*2^(r+s) < 3*(r+2)*(1+(s+1)*(r+2))):r≤7 ∧ s≤5:=by
  have lin (k:ℕ):k+1≤2^k:=by
    induction k with
    | zero=>decide
    | succ k ih=>rw [pow_succ];omega
  have square (k:ℕ):(k+2)^2≤5*2^k:=by
    cases k with
    | zero=>decide
    | succ k=>
      induction k with
      | zero=>decide
      | succ k ih=>
        rw [pow_succ (n:=k+1)]
        nlinarith only [ih,Nat.zero_le k,Nat.zero_le (k^2)]
  have largeR (k:ℕ):3*(8+k+2)*(8+k+3)≤2*2^(8+k):=by
    induction k with
    | zero=>decide
    | succ k ih=>
      rw [←Nat.add_assoc,pow_succ]
      nlinarith only [ih,Nat.zero_le k,Nat.zero_le (k^2)]
  have largeS (k:ℕ):6+15*(6+k+1)≤2*2^(6+k):=by
    induction k with
    | zero=>decide
    | succ k ih=>rw [←Nat.add_assoc,pow_succ];omega
  rw [pow_add] at H
  constructor
  · by_contra! bad
    have L:=largeR (r-8)
    rw [show 8+(r-8)=r by omega] at L
    have u:1+(s+1)*(r+2)≤2^s*(r+3):=by
      have a:=Nat.mul_le_mul_right (r+2) (lin s)
      have b:=Nat.two_pow_pos s
      nlinarith only [a,b]
    have h:2*2^r*2^s < (3*(r+2)*(r+3))*2^s:=by
      nlinarith only [H,Nat.mul_le_mul_left (3*(r+2)) u]
    exact (not_lt_of_ge L) (Nat.lt_of_mul_lt_mul_right h)
  · by_contra! bad
    have L:=largeS (s-6)
    rw [show 6+(s-6)=s by omega] at L
    have u:r+2≤2*2^r:=by have a:=lin r;have b:=Nat.two_pow_pos r;omega
    have v:=Nat.mul_le_mul_left (s+1) (square r)
    have h:2*2^s*2^r < (6+15*(s+1))*2^r:=by
      nlinarith only [H,u,v]
    exact (not_lt_of_ge L) (Nat.lt_of_mul_lt_mul_right h)

#print axioms run_pair_limits
end MinkowskiSeparation.MixedGrowth


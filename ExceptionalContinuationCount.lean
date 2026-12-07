import SharpAreaWindow
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.Jump

/-- Count length-k binary continuations for which a prefix, including the
starting or terminal prefix, has denominator product at most six times scale. -/
def crossingWords (M b d:ℕ) : ℕ → ℕ
  | 0 => if b*d ≤ 6*M then 1 else 0
  | k+1 => if b*d ≤ 6*M then 2^(k+1) else
      crossingWords (2*M) b (b+d) k + crossingWords (2*M) (b+d) d k

theorem crossingWords_bound (M b d k:ℕ) (bp:0 < b) (dp:0 < d):
    crossingWords M b d k*(b*d) ≤ 6*M*2^k:=by
  induction k generalizing M b d with
  | zero=>
    simp only [crossingWords,pow_zero,mul_one]
    split <;> simp_all
  | succ k ih=>
    rw [crossingWords]
    split
    · rename_i cheap
      simpa only [mul_comm] using Nat.mul_le_mul_right (2^(k+1)) cheap
    · let L:=crossingWords (2*M) b (b+d) k
      let R:=crossingWords (2*M) (b+d) d k
      have hL:L*(b*(b+d)) ≤ 6*(2*M)*2^k:=ih (2*M) b (b+d) bp (by omega)
      have hR:R*((b+d)*d) ≤ 6*(2*M)*2^k:=ih (2*M) (b+d) d (by omega) dp
      apply Nat.le_of_mul_le_mul_right ?_ (show 0 < b+d by omega)
      calc
        (L+R)*(b*d)*(b+d)=L*(b*(b+d))*d+R*((b+d)*d)*b:=by ring
        _ ≤ 6*(2*M)*2^k*d+6*(2*M)*2^k*b:=
          Nat.add_le_add (Nat.mul_le_mul_right d hL) (Nat.mul_le_mul_right b hR)
        _ = 6*M*2^(k+1)*(b+d):=by rw [pow_succ];ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_million_exceptional (k:ℕ):
    crossingWords (2^3000000) cell3000000.b cell3000000.d k*2^429734 < 2^k:=by
  let M:ℕ:=2^3000000
  let b:=cell3000000.b
  let d:=cell3000000.d
  let C:=crossingWords M b d k
  have cap:6*M*2^429734 < b*d:=by decide +kernel
  have low:C*(b*d) ≤ 6*M*2^k:=crossingWords_bound _ _ _ _ (by decide +kernel) (by decide +kernel)
  change C*2^429734 < 2^k
  by_cases z:C=0
  · rw [z,zero_mul];positivity
  · have cut:=Nat.mul_lt_mul_of_pos_left cap (Nat.pos_of_ne_zero z)
    by_contra! h
    have lim:=Nat.mul_le_mul_left (6*M) h
    have eq:6*M*(C*2^429734)=C*(6*M*2^429734):=by ring
    omega
#print axioms crossingWords_bound
#print axioms three_million_exceptional
end MinkowskiSeparation.Bisection


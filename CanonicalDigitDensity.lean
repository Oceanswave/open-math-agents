import BinaryDigitPotential
import LowerFixedBisection
namespace MinkowskiSeparation.DigitBalance
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820

private theorem numeric_cut {n k:ℕ} (large:256 ≤ n) (kn:k ≤ n)
    (size:(2:ℚ)^n ≤ (4*(8/7:ℚ)^(n-k)*(18/5:ℚ)^k)^2) : 9*n < 50*k:=by
  let r:ℚ:=8/7
  let u:ℚ:=18/5
  let v:ℚ:=u/r
  let A:ℚ:=(2:ℚ)^50/(r^100*v^18)
  have vg:1 ≤ v:=by norm_num [v,r,u]
  have rp:0 < r:=by norm_num [r]
  have vp:0 < v:=lt_of_lt_of_le zero_lt_one vg
  have ag:1 ≤ A:=by norm_num [A,v,r,u]
  have check:(16:ℚ)^50 < A^256:=by decide +kernel
  by_contra! few
  have expr:r^(n-k)*u^k=r^n*v^k:=by
    have ur:u=r*v:=by norm_num [r,u,v]
    calc
      r^(n-k)*u^k=r^(n-k)*(r*v)^k:=by nth_rw 1 [ur]
      _ = r^n*v^k:=by rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel kn]
  have sq:(2:ℚ)^n ≤ 16*r^(2*n)*v^(2*k):=by
    change (2:ℚ)^n ≤ (4*r^(n-k)*u^k)^2 at size
    rw [mul_assoc,expr] at size
    rw [Nat.mul_comm 2 n,Nat.mul_comm 2 k,pow_mul,pow_mul]
    nlinarith only [size]
  have raised:=pow_le_pow_left₀ (show (0:ℚ) ≤ 2^n by positivity) sq 50
  simp only [mul_pow,←pow_mul] at raised
  have cut:v^(2*k*50) ≤ v^(18*n):=pow_le_pow_right₀ vg (by omega)
  have limit:(2:ℚ)^(50*n) ≤ 16^50*r^(100*n)*v^(18*n):=by
    rw [show 50*n=n*50 by omega,show 100*n=2*n*50 by omega]
    exact raised.trans (mul_le_mul_of_nonneg_left cut (by positivity))
  have aa:A^n ≤ 16^50:=by
    dsimp only [A];rw [div_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (mul_pos (pow_pos rp _) (pow_pos vp _))).mpr
    linarith only [limit]
  exact (not_lt_of_ge ((pow_le_pow_right₀ ag large).trans aa)) check

theorem cell_digit_balance (bit:Bool) (n i:ℕ) (hi:i < 2^n) (large:256 ≤ n)
    (prod:2^n ≤ (mesh n i).b*(mesh n i).d):9*n < 50*countBit bit n i:=by
  let b:ℚ:=(mesh n i).b
  let d:ℚ:=(mesh n i).d
  have bp:0 ≤ b:=by dsimp [b];positivity
  have dp:0 ≤ d:=by dsimp [d];positivity
  have sum:b+d ≤ potential (if bit then b else d) (if bit then d else b):=by
    cases bit
    · simpa only [Bool.false_eq_true,if_false,add_comm] using sum_le d b
    · simpa only [Bool.true_eq,if_true] using sum_le b d
  have grow:=(sum.trans (word_growth bit n i hi))
  have big:(2:ℚ)^n ≤ b*d:=by dsimp [b,d];exact_mod_cast prod
  apply numeric_cut large (count_le bit n i)
  apply big.trans
  apply le_trans _ (pow_le_pow_left₀ (add_nonneg bp dp) grow 2)
  nlinarith only [sq_nonneg b,sq_nonneg d,mul_nonneg bp dp]

theorem canonical_digits {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (bit:Bool) {N:ℕ} (lo:256 ≤ N):
    9*N < 50*countBit bit N ⌊(2:ℝ)^N*x⌋₊:=by
  let n:=N-16
  have e:16+n=N:=by dsimp [n];omega
  obtain ⟨form,sz⟩:=shape n
  have box:=hx n
  obtain ⟨l,r⟩:=mem_cell.mp box
  have unit_:=unit (seed 0 (hx 0))
  have id:⌊(2:ℝ)^(16+n)*x⌋₊=(path n).j:=by
    apply (Nat.floor_eq_iff (mul_nonneg (by positivity) unit_.1.le)).mpr
    refine ⟨l,lt_of_le_of_ne r ?_⟩
    intro same
    apply Orbit.no_left_dyadic hf unit_ fx (16+n) ((path n).j+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^(16+n)≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact same
  have grow:=product_large n
  rw [form] at grow
  rw [←e,id]
  exact cell_digit_balance bit (16+n) _ sz (by omega) grow
#print axioms cell_digit_balance
#print axioms canonical_digits
end MinkowskiSeparation.DigitBalance


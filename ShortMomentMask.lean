import FastCertifiedRows
set_option maxRecDepth 16000
namespace FourthKernel.Moments
open PrimeFourthFields PrimeFourthWide Finset

def periodMask (n j:ℕ):ℕ:=
  ((widePow (64*((n+63)/64))-1)/18446744073709551615)*indexMask 6 j

private theorem repeat_modulus (t a:ℕ):
    pack (2^64) (List.replicate t a)*18446744073709551615=(2^(64*t)-1)*a:=by
  induction t with
  | zero=>simp [pack]
  | succ t ih=>
    rw [List.replicate_succ,pack,show 64*(t+1)=64*t+64 by omega,pow_add]
    have p:=Nat.two_pow_pos (64*t)
    have v:2^(64*t)-1+1=2^(64*t):=by omega
    have h:=congrArg (fun k:ℕ=>k*18446744073709551616) v
    have z:2^(64*t)*2^64-1=(2^(64*t)-1)*2^64+18446744073709551615:=by
      change 2^(64*t)*18446744073709551616-1=(2^(64*t)-1)*18446744073709551616+18446744073709551615
      simp only [Nat.add_mul,one_mul] at h;omega
    rw [z]
    nlinarith only [congrArg (fun k:ℕ=>2^64*k) ih]

private theorem period_packed (n j:ℕ):
    periodMask n j=pack (2^64) (List.replicate ((n+63)/64) (indexMask 6 j)):=by
  let t:=(n+63)/64
  have full:=repeat_modulus t 1
  simp only [mul_one] at full
  unfold periodMask
  rw [widePow_eq,←full,Nat.mul_div_cancel _ (by decide)]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0<18446744073709551615)
  rw [repeat_modulus,←full];ring

private theorem repeat_bit {a:ℕ} (fit:a<2^64) (t:ℕ) {i:ℕ} (hi:i<64*t):
    (pack (2^64) (List.replicate t a)).testBit i=a.testBit (i%64):=by
  induction t generalizing i with
  | zero=>omega
  | succ t ih=>
    rw [List.replicate_succ,pack,Nat.testBit_two_pow_mul_add _ fit]
    by_cases sm:i<64
    · simp [sm,Nat.mod_eq_of_lt sm]
    · rw [if_neg sm,ih (by omega),show (i-64)%64=i%64 by omega]

theorem short_mask_bit {n j i:ℕ} (jk:j<6) (ix:i<n):(periodMask n j).testBit i=i.testBit j:=by
  rw [period_packed,repeat_bit (a:=indexMask 6 j) (index_mask_fits ..) _ (by omega)]
  rw [index_mask_bit (i:=i%64) jk (by omega)]
  change (i%2^6).testBit j=_
  rw [Nat.testBit_mod_two_pow,decide_eq_true jk,Bool.true_and]

def smallStripe (n x start:ℕ):ℕ:=
  (2^start)*ones n (x &&& periodMask n start)+(2^(start+1))*ones n (x &&& periodMask n (start+1))

theorem short_stripe_eq {k n x j:ℕ} (h:j+1<6) (six:6≤k) (fit:n≤2^k) (size:x<2^n):
    smallStripe n x j=stripeSum k n x j 2:=by
  have masks {a:ℕ} (small:a<6):x &&& periodMask n a=x &&& indexMask k a:=by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases ix:i<n
    · rw [short_mask_bit small ix,index_mask_bit (by omega) (by omega)]
    · rw [Nat.testBit_lt_two_pow (size.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
      rfl
  simp [smallStripe,stripeSum,Finset.sum_range_succ,masks (show j < 6 by omega),masks h]

#print axioms period_packed
#print axioms short_mask_bit
#print axioms short_stripe_eq
end FourthKernel.Moments


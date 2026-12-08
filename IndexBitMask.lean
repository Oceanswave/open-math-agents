import WideRows
namespace FourthKernel.Moments
open PrimeFourthWide

def indexMask : ℕ→ℕ→ℕ
  | 0,_=>0
  | k+1,j=>
    let w:=2^k
    if j=k then (widePow w-1) <<< w
    else let z:=indexMask k j;(z <<< w)+z

private theorem next_mask (k j:ℕ):indexMask (k+1) j=
    let B:=2^(2^k)
    if j=k then B*(B-1)+0 else B*indexMask k j+indexMask k j:=by
  simp only [indexMask,widePow_eq,Nat.shiftLeft_eq,Nat.add_zero]
  split <;> ring

theorem index_mask_fits (k j:ℕ):indexMask k j<2^(2^k):=by
  induction k with
  | zero=>norm_num [indexMask]
  | succ k ih=>
    let B:=2^(2^k)
    have bp:0<B:=by dsimp[B];positivity
    rw [next_mask,pow_succ 2 k,pow_mul]
    change (if j=k then B*(B-1)+0 else B*indexMask k j+indexMask k j) < B^2
    have less (x y:ℕ) (hx:x < B) (hy:y < B):B*x+y < B^2:=by
      calc B*x+y < B*x+B:=Nat.add_lt_add_left hy _
           _=B*(x+1):=by ring
           _≤B*B:=Nat.mul_le_mul_left _ hx
           _=B^2:=by ring
    split
    · exact less _ _ (by omega) bp
    · exact less _ _ ih ih

theorem index_mask_bit {k j i:ℕ} (jk:j < k) (ik:i < 2^k):
    (indexMask k j).testBit i=i.testBit j:=by
  induction k generalizing i j with
  | zero=>omega
  | succ k ih=>
    let w:=2^k
    have wp:0<w:=by dsimp[w];positivity
    have ik':i < w*2:=by simpa only [w,pow_succ] using ik
    rw [next_mask];dsimp only
    by_cases top:j=k
    · subst j;rw [if_pos rfl]
      rw [Nat.testBit_two_pow_mul_add _ (by positivity : 0<(2:ℕ)^w)]
      by_cases low:i < w
      · rw [if_pos low,Nat.testBit_lt_two_pow low];simp
      · have iw:i=w*1+(i-w):=by omega
        have rem:i-w < w:=by omega
        conv_rhs=>rw [iw,Nat.testBit_two_pow_mul_add _ rem]
        simp [show ¬i < 2^k from low,Nat.testBit_two_pow_sub_one,rem,w] at *
    · rw [if_neg top,Nat.testBit_two_pow_mul_add _ (index_mask_fits k j)]
      have jt:j < k:=by omega
      by_cases low:i < w
      · rw [if_pos low];exact ih jt low
      · have iw:i=w*1+(i-w):=by omega
        have rem:i-w < w:=by omega
        rw [if_neg low,ih jt rem]
        conv_rhs=>rw [iw,Nat.testBit_two_pow_mul_add _ rem,if_pos jt]

#print axioms index_mask_fits
#print axioms index_mask_bit
end FourthKernel.Moments


import PrimitiveQuarticBoxDirections
import Mathlib.NumberTheory.PrimeCounting
namespace PowerfulEuclid.EqualityCase
open Finset

def largePrimeSquare (B x y:ℕ):Prop:=∃p:ℕ,B < p ∧ p.Prime ∧ p^2∣x^4+y^4
abbrev squareTailBox (B H:ℕ):=Census H (fun a b=>(a+1).Coprime (b+1) ∧ largePrimeSquare B (a+1) (b+1))

theorem prime_square_root_cap {p:ℕ} (hp:p.Prime):Nat.card (Root (p^2)) ≤ 4:=by
  rw [prime_power_root_number hp (by decide),rootNumber]
  split <;> split <;> decide

theorem large_square_divisor_bound {x y p H:ℕ} (xp:0 < x) (xh:x≤H) (yh:y≤H) (dv:p^2∣x^4+y^4):
    p ≤ 2*H^2:=by
  have le_:=Nat.le_of_dvd (by positivity : 0 < x^4+y^4) dv
  have hs:=add_le_add (Nat.pow_le_pow_left xh 4) (Nat.pow_le_pow_left yh 4)
  by_contra! high
  have big:=Nat.pow_lt_pow_left high (by decide : 2≠0)
  nlinarith only [le_,hs,big,Nat.zero_le (H^4)]

def squarePrimes (B H:ℕ):Finset ℕ:=(2*H^2).primesLE.filter (B < ·)

theorem square_tail_count (B H:ℕ):
    Nat.card (squareTailBox B H) ≤ ∑p∈squarePrimes B H,Nat.card (primitiveDivBox H (p^2)):=by
  classical
  let S:=squarePrimes B H
  let tag (u:squareTailBox B H):Σ p:S,primitiveDivBox H (p.val^2):=by
    let p:=Classical.choose u.property.2
    have spec:=Classical.choose_spec u.property.2
    have b:p≤2*H^2:=large_square_divisor_bound (Nat.succ_pos _) u.val.1.isLt u.val.2.isLt spec.2.2
    exact ⟨⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b,spec.2.1⟩,spec.1⟩⟩,u.val,u.property.1,spec.2.2⟩
  have inj:Function.Injective tag:=by
    intro v w eq
    exact Subtype.ext (congrArg (fun u:(Σ p:S,primitiveDivBox H (p.val^2))=>u.2.val) eq)
  have h:=Nat.card_le_card_of_injective tag inj
  rw [Nat.card_sigma] at h
  change Nat.card (squareTailBox B H) ≤ ∑p∈S,Nat.card (primitiveDivBox H (p^2))
  rw [←Finset.sum_coe_sort S (fun p=>Nat.card (primitiveDivBox H (p^2)))]
  exact h

theorem prime_square_local_small {H p:ℕ} (hp:p.Prime):
    (Nat.card (primitiveDivBox H (p^2)):ℝ) ≤ 4*(H:ℝ)^2/(p:ℝ)^2+4*H:=by
  have h:=primitive_box_small_modulus H (p^2) (pow_pos hp.pos _)
  have cap:=prime_square_root_cap hp
  have n:=h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H cap))
  have k:((H/p^2:ℕ):ℝ)*(p:ℝ)^2≤H:=by exact_mod_cast Nat.div_mul_le_self H (p^2)
  have pos:0<(p:ℝ)^2:=by exact_mod_cast (pow_pos hp.pos 2)
  have kd:= (le_div_iff₀ pos).mpr k
  have more:=mul_le_mul_of_nonneg_left kd (by positivity : (0:ℝ)≤4*H)
  have c:(Nat.card (primitiveDivBox H (p^2)):ℝ)≤4*(H:ℝ)*(((H/p^2:ℕ):ℝ)+1):=by exact_mod_cast n
  calc _ ≤ 4*(H:ℝ)*(((H/p^2:ℕ):ℝ)+1):=c
       _ ≤ 4*H*((H:ℝ)/(p:ℝ)^2)+4*H:=by linarith only [more]
       _ = _:=by ring

theorem prime_square_local_large {H p:ℕ} (hp:p.Prime) (big:H < p):
    Nat.card (primitiveDivBox H (p^2)) ≤ 4:=
  (primitive_box_large_modulus H (p^2) (Nat.pow_lt_pow_left big (by decide))).trans (prime_square_root_cap hp)

#print axioms square_tail_count
#print axioms prime_square_local_small
#print axioms prime_square_local_large
end PowerfulEuclid.EqualityCase


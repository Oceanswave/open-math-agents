import QuantitativeFareyStep
import CriticalDigitMotifs
import ContactSixDigits
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiLocalSlopes.Mesh

def part (w n j k:ℕ):ℕ:=w/2^(n-(j+k))%2^k

theorem block_part (s:ℕ→Bool) (b n j k:ℕ) (fit:j+k ≤ n):
    part (block s b n) n j k=block s (b+j) k:=by
  let d:=n-(j+k)
  have whole:=block_append s b (j+k) d
  have remain:=block_lt s (b+(j+k)) d
  have low:0 < 2^d:=Nat.two_pow_pos _
  have px:block s b n/2^d=block s b (j+k):=by
    rw [show n=j+k+d by dsimp[d];omega,whole,Nat.mul_add_div low,Nat.div_eq_of_lt remain,Nat.add_zero]
  unfold part
  change (block s b n/2^d)%2^k=_
  rw [px,block_append,Nat.mul_add_mod,Nat.mod_eq_of_lt (block_lt ..)]

def zeros : ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,w=>zeros n (w/2)+(if w%2=0 then 1 else 0)

theorem zeros_block (s:ℕ→Bool) (b n:ℕ):(zeros n (block s b n):ℤ)=subcounts (zeroPrefix s) b n:=by
  induction n with
  | zero=>simp [zeros,subcounts]
  | succ n ih=>
    have d:=zero_delta s b n
    have div (r:ℕ) (h:r<2):(2*block s b n+r)/2=block s b n:=by omega
    have rem (r:ℕ) (h:r<2):(2*block s b n+r)%2=r:=by omega
    cases tag:s (b+n) <;> simp only [zeros,block.eq_2,tag,Bool.false_eq_true,if_true,if_false,div 0 (by decide),div 1 (by decide),rem 0 (by decide),rem 1 (by decide),Nat.cast_add,Nat.cast_one,Nat.cast_zero] at d ⊢ <;>norm_num at * <;>omega

def initialForbidden:List (ℕ×ℕ):=[(3,4),(3,2),(4,6),(7,63),(9,238),(10,494),(11,1006),(6,0),(6,63)]
def initialPass (w:ℕ):Bool:=initialForbidden.all (fun v=>(List.range (13-v.1)).all (fun j=>part w 12 j v.1 != v.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem initial_table:∀w:Fin 4096,initialPass w.val=true →
    (∀h:Fin 6,zeros h.val (part w.val 12 6 h.val)≤1) ∧
    1≤zeros 6 (part w.val 12 6 6) ∧ zeros 6 (part w.val 12 6 6)≤2:=by decide +kernel

theorem mixed_six_blocks {s:ℕ→Bool} {b:ℕ} (mixed:Mixed s b (b+6)):
    block s b 6≠0 ∧ block s b 6≠63:=by
  have bit_ (i:ℕ) (fit:i<6):part (block s b 6) 6 i 1=(if s (b+i) then 1 else 0):=by
    rw [block_part _ _ _ _ _ (by omega)];simp [block]
  have zeros6:∀i:Fin 6,part 0 6 i.val 1=0:=by decide
  have ones6:∀i:Fin 6,part 63 6 i.val 1=1:=by decide
  constructor
  · intro eq
    obtain ⟨j,jb,ju,sym⟩:=mixed true
    have bit:=bit_ (j-b) (by omega)
    rw [eq,Nat.add_sub_of_le jb,sym,if_pos rfl,zeros6 ⟨_,by omega⟩] at bit
    omega
  · intro eq
    obtain ⟨j,jb,ju,sym⟩:=mixed false
    have bit:=bit_ (j-b) (by omega)
    rw [eq,Nat.add_sub_of_le jb,sym,if_neg (by decide),ones6 ⟨_,by omega⟩] at bit
    omega

#print axioms initial_table
#print axioms mixed_six_blocks
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


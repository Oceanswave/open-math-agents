import RunStartVariation
import MixedRows
namespace FourthKernel.RunStatistics
open FourthKernel.Tail FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal
open PrimeFourthUniversal.Mixed PrimeFourthWindows PrimeFourthWide Finset OMA.S_oeis_a121571

def bits (w:ℕ):Finset ℕ:=w.bitIndices.toFinset
theorem mem_bits {q w:ℕ}:q∈bits w ↔ w.testBit q=true:=by simp [bits,Nat.mem_bitIndices]
theorem card_bits {b w:ℕ} (fit:w<2^b) (cap:b<4294967295):(bits w).card=ones b w:=by
  rw [bits,List.toFinset_card_of_nodup Nat.bitIndices_nodup,ones_eq _ _ fit cap]

theorem mem_exception_indices {q r:ℕ}:q∈exceptionIndices r ↔ ¬Rep (240*q+r):=by
  simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq]

def missingWord (b r:ℕ):ℕ:=(2^b-1) ^^^ lowWord b r

theorem missing_below (b r:ℕ):missingWord b r<2^b:=by
  have lo:lowWord b r<2^b:=by
    rw [lowWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos b;omega) lo

theorem exception_mask {r b:ℕ} (fit:r<240) (bound:240*b+r≤340250525752)
    (total:ones b (missingWord b r)=totals[r]!):bits (missingWord b r)=exceptionIndices r:=by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro q mem
    have bit:=mem_bits.mp mem
    have lt:q<b:=by
      by_contra! large
      exact (not_le_of_gt (missing_below b r)) ((Nat.pow_le_pow_right (by decide : 0<2) large).trans (Nat.ge_two_pow_of_testBit bit))
    have link:=low_bits (b:=b) (r:=r) (q:=q) (by omega) lt fit (by omega)
    apply mem_exception_indices.mpr
    intro rep
    rw [missingWord,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true lt,link.mp rep] at bit
    contradiction
  · rw [card_bits (missing_below b r) (by omega),cardinal_for_moment r fit,total]

def newStarts (w prev:ℕ):ℕ:=w ^^^ (w &&& prev)
theorem new_starts_bit (w prev i:ℕ):(newStarts w prev).testBit i=true ↔
    w.testBit i=true ∧ prev.testBit i=false:=by
  rw [newStarts,Nat.testBit_xor,Nat.testBit_and]
  cases w.testBit i <;> cases prev.testBit i <;> decide

theorem starts_from_words {w prev r:ℕ} (fit:r<240)
    (current:bits w=exceptionIndices r)
    (previous:bits prev=exceptionIndices ((r+239)%240)):
    classStarts r=(bits (newStarts w (prev <<< (if r=0 then 1 else 0)))).image (fun q=>240*q+r):=by
  classical
  have lookup {j z v:ℕ} (eq:bits v=exceptionIndices z):v.testBit j=true ↔ ¬Rep (240*j+z):=by
    rw [←mem_bits,eq,mem_exception_indices]
  have prior (q:ℕ) (pos:0<240*q+r):
      (prev <<< (if r=0 then 1 else 0)).testBit q=true ↔ ¬Rep (240*q+r-1):=by
    by_cases zero:r=0
    · subst r
      simp only [if_true,Nat.testBit_shiftLeft,decide_eq_true (show 1≤q by omega),Bool.true_and]
      rw [lookup previous]
      rw [show 240*(q-1)+(0+239)%240=240*q+0-1 by omega]
    · simp only [if_neg zero,Nat.shiftLeft_zero]
      rw [lookup previous]
      rw [show 240*q+(r+239)%240=240*q+r-1 by omega]
  ext n
  simp only [classStarts,mem_filter,mem_image,mem_bits,new_starts_bit,mem_all_exception,not_not]
  constructor
  · rintro ⟨col,good⟩
    obtain ⟨q,m,rfl⟩:=mem_image.mp col
    have bad:¬Rep (240*q+r):=mem_exception_indices.mp m
    have p:0<240*q+r:=Nat.pos_of_ne_zero (fun e=>bad (e ▸ zero_represented))
    exact ⟨q,⟨(lookup current).mpr bad,Bool.eq_false_iff.mpr (fun t=>(prior q p).mp t good)⟩,rfl⟩
  · rintro ⟨q,⟨m,un⟩,rfl⟩
    have bad:¬Rep (240*q+r):=(lookup current).mp m
    have p:0<240*q+r:=Nat.pos_of_ne_zero (fun e=>bad (e ▸ zero_represented))
    refine ⟨mem_image.mpr ⟨q,mem_exception_indices.mpr bad,rfl⟩,?_⟩
    by_contra no
    have hit:=(prior q p).mpr no
    rw [un] at hit
    contradiction

theorem row_starts_card {w prev r b:ℕ} (fit:r<240) (wlim:w<2^b) (cap:b<4294967295)
    (W:bits w=exceptionIndices r) (P:bits prev=exceptionIndices ((r+239)%240)):
    (classStarts r).card=ones b (newStarts w (prev <<< (if r=0 then 1 else 0))):=by
  rw [starts_from_words fit W P,card_image_of_injOn (fun a _ c _ eq=>by omega),card_bits _ cap]
  exact Nat.xor_lt_two_pow wlim (lt_of_le_of_lt Nat.and_le_left wlim)

#print axioms exception_mask
#print axioms starts_from_words
#print axioms row_starts_card
end FourthKernel.RunStatistics


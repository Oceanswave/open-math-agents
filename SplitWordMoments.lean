import SplitExact
import WeightedPopulation
namespace FourthKernel.Moments
open Finset PrimeFourthWide PrimeFourthWindows.SplitCount

private theorem bit_lt_width {x s i:ℕ} (fit:x<2^s) (hit:i∈bits x):i<s:=by
  by_contra! high
  exact (not_le_of_gt fit) ((Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.ge_two_pow_of_testBit (mem_bits.mp hit)))

theorem split_word_moment {x l h s w E F G:ℕ} (cap:s+w<4294967295)
    (size:x<2^(s+w)) (lf:l<2^s) (hf:h<2^w) (fit:s+w≤2^E) (lfit:s≤2^F) (hfit:w≤2^G)
    (before:∀ i,i<s → x.testBit i=l.testBit i) (after:∀ i,i<w → x.testBit (s+i)=h.testBit i):
    weightedPopulation E (s+w) x=weightedPopulation F s l+s*ones w h+weightedPopulation G w h:=by
  classical
  let high:Finset ℕ:=(bits h).image (fun i=>s+i)
  have sets:bits x=bits l ∪ high:=by
    ext i
    constructor
    · intro hit
      have lt:=bit_lt_width size hit
      by_cases lo:i<s
      · exact mem_union_left _ (mem_bits.mpr ((before i lo) ▸ mem_bits.mp hit))
      · apply mem_union_right;apply mem_image.mpr
        refine ⟨i-s,?_,by omega⟩
        apply mem_bits.mpr
        have eq:=after (i-s) (by omega)
        rw [show s+(i-s)=i by omega] at eq
        exact eq ▸ mem_bits.mp hit
    · intro hit
      rcases mem_union.mp hit with a|b
      · exact mem_bits.mpr ((before i (bit_lt_width lf a)).symm ▸ mem_bits.mp a)
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp b
        exact mem_bits.mpr ((after i (bit_lt_width hf hi)).symm ▸ mem_bits.mp hi)
  have dis:Disjoint (bits l) high:=by
    apply disjoint_left.mpr
    intro i lo hi
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi
    have := bit_lt_width lf lo
    omega
  have ct:(bits h).card=ones w h:=by rw [ones_eq _ _ hf (by omega),card_bits]
  rw [weighted_population_eq size fit cap,weighted_population_eq lf lfit (by omega),
    weighted_population_eq hf hfit (by omega)]
  change (∑ i∈bits x,i)=(∑ i∈bits l,i)+s*ones w h+∑ i∈bits h,i
  rw [sets,sum_union dis]
  dsimp only [high]
  rw [sum_image (fun _ _ _ _ eq=>Nat.add_left_cancel eq),sum_add_distrib,sum_const,nsmul_eq_mul,ct]
  simp [mul_comm,add_assoc]

#print axioms split_word_moment
end FourthKernel.Moments


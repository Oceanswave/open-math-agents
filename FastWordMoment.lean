import LaneWeightSemantics
import WeightStripes
open private FourthKernel.Moments.expand_index from WeightedPopulation
namespace FourthKernel.Moments
open Finset PrimeFourthWide

private theorem mask_count {k n x:ℕ} (sz:x<2^n) (fit:n≤2^k) (cap:n<4294967295) {j:ℕ} (jk:j<k):
    2^j*ones n (x &&& indexMask k j)=∑ i∈x.bitIndices.toFinset,if i.testBit j then 2^j else 0:=by
  classical
  let z:=x &&& indexMask k j
  have zfit:z<2^n:=(show z≤x from Nat.and_le_left).trans_lt sz
  have sets:z.bitIndices.toFinset=x.bitIndices.toFinset.filter (fun i=>i.testBit j=true):=by
    ext i
    simp only [List.mem_toFinset,Nat.mem_bitIndices,mem_filter]
    have low (h:x.testBit i=true):i<2^k:=by
      have sm:i < n:=by
        by_contra! large
        exact (not_le_of_gt sz) ((Nat.pow_le_pow_right (by decide : 0<2) large).trans (Nat.ge_two_pow_of_testBit h))
      omega
    simp only [z,Nat.testBit_and,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨a,b⟩;exact ⟨a,index_mask_bit jk (low a) ▸ b⟩
    · rintro ⟨a,b⟩;exact ⟨a,(index_mask_bit jk (low a)).symm ▸ b⟩
  change 2^j*ones n z=_
  rw [ones_eq n z zfit cap,←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z)),sets,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp

theorem low_six_weight {k n x:ℕ} (sz:x<2^n) (fit:n≤2^k) (cap:n<4294967295) (six:6≤k):
    stripeSum k n x 0 6=∑ i∈x.bitIndices.toFinset,i%64:=by
  classical
  unfold stripeSum
  simp only [Nat.zero_add]
  calc (∑ j∈range 6,2^j*ones n (x &&& indexMask k j))=
        ∑ j∈range 6,∑ i∈x.bitIndices.toFinset,if i.testBit j then 2^j else 0:=by
          apply sum_congr rfl
          intro j hj
          exact mask_count sz fit cap ((mem_range.mp hj).trans_le six)
       _=∑ i∈x.bitIndices.toFinset,∑ j∈range 6,if i.testBit j then 2^j else 0:=Finset.sum_comm
       _=∑ i∈x.bitIndices.toFinset,i%64:=by
          apply sum_congr rfl
          intro i hi
          have eq:=FourthKernel.Moments.expand_index (k:=6) (i:=i%2^6) (Nat.mod_lt _ (by decide))
          change _ = i%2^6
          rw [←eq]
          apply sum_congr rfl
          intro j hj
          rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hj),Bool.true_and]

def fastMoment (k n x:ℕ):ℕ:=64*packedHigh n x+stripeSum k n x 0 6

theorem fast_moment_eq {k n x:ℕ} (sz:x<2^n) (fit:n≤2^k) (cap:n<4294967295) (six:6≤k):
    fastMoment k n x=weightedPopulation k n x:=by
  rw [fastMoment,packed_high_spec sz cap,low_six_weight sz fit cap six,weighted_population_eq sz fit cap,
    Finset.mul_sum,←Finset.sum_add_distrib]
  exact sum_congr rfl (fun i _=>Nat.div_add_mod ..)

#print axioms low_six_weight
#print axioms fast_moment_eq
end FourthKernel.Moments


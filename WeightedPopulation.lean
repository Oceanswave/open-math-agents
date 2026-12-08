import IndexBitMask
namespace FourthKernel.Moments
open PrimeFourthWide Finset

def weightedPopulation (k n word:ℕ):ℕ:=
  ∑ j∈range k,2^j*ones n (word &&& indexMask k j)

private theorem expand_index {i k:ℕ} (small:i < 2^k):
    (∑ j∈range k,if i.testBit j then 2^j else 0)=i:=by
  classical
  have set_:(range k).filter (fun j=>i.testBit j=true)=i.bitIndices.toFinset:=by
    ext j
    simp only [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    exact ⟨And.right,fun hit=>⟨by by_contra! high;exact (not_le_of_gt small) ((Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.ge_two_pow_of_testBit hit)),hit⟩⟩
  rw [←Finset.sum_filter,set_];simp [List.sum_toFinset _ Nat.bitIndices_nodup]

theorem weighted_population_eq {k n x:ℕ} (sz:x < 2^n) (fit:n≤2^k) (cap:n<4294967295):
    weightedPopulation k n x=∑ i∈x.bitIndices.toFinset,i:=by
  classical
  let A:=x.bitIndices.toFinset
  have low {i:ℕ} (mem:i∈A):i < n:=by
    have bit:=Nat.mem_bitIndices.mp (List.mem_toFinset.mp mem)
    by_contra! high
    exact (not_le_of_gt sz) ((Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.ge_two_pow_of_testBit bit))
  have counts (j:ℕ) (jk:j < k):ones n (x &&& indexMask k j)= (A.filter (fun i=>i.testBit j=true)).card:=by
    let z:=x &&& indexMask k j
    have small:z < 2^n:=(show z≤x from Nat.and_le_left).trans_lt sz
    have sets:z.bitIndices.toFinset=A.filter (fun i=>i.testBit j=true):=by
      ext i
      simp only [List.mem_toFinset,Nat.mem_bitIndices,mem_filter]
      constructor
      · intro w
        obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ w)
        have ai:i∈A:=List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr a)
        exact ⟨ai,(index_mask_bit jk ((low ai).trans_le fit)) ▸ b⟩
      · rintro ⟨ai,b⟩
        change (x &&& indexMask k j).testBit i=true
        rw [Nat.testBit_and,Bool.and_eq_true_iff,index_mask_bit jk ((low ai).trans_le fit)]
        exact ⟨Nat.mem_bitIndices.mp (List.mem_toFinset.mp ai),b⟩
    change ones n z=_
    rw [ones_eq n z small cap,←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z)),sets]
  unfold weightedPopulation
  calc (∑ j∈range k,2^j*ones n (x &&& indexMask k j))=
         ∑ j∈range k,∑ i∈A,if i.testBit j then 2^j else 0:=by
           apply sum_congr rfl
           intro j hj;rw [counts j (mem_range.mp hj),←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm];simp
       _=∑ i∈A,∑ j∈range k,if i.testBit j then 2^j else 0:=Finset.sum_comm
       _=∑ i∈A,i:=sum_congr rfl (fun i hi=>expand_index ((low hi).trans_le fit))

#print axioms weighted_population_eq
end FourthKernel.Moments


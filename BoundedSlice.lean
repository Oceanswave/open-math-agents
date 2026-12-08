import SlicedPopulation
namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthWide PrimeFourthBand

private theorem normalized_bit {k b s q : ℕ} (cert : certified k b) (base : Compact.base k=s) (lo : s ≤ q) (hi : q < b) :
    (field (fastRow (Compact.build k b)) k).testBit (q-s)=(PrimeFourthChunks.whole weights k).testBit q := by
  have h := read_bit cert q hi
  simpa only [readWord,base,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and] using h

theorem shorten_slice {j k b B s w z len : ℕ} (orig : certified k b) (smaller : certified k B)
    (base : Compact.base k=s) (start : s ≤ z*w) (fits : z*w+len ≤ B) (end_ : B ≤ b) :
    combinedSlice j k b s w z len=combinedSlice j k B s w z len := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases small : i < len
  · have low : s ≤ z*w+i := by omega
    have eq := (normalized_bit orig base low (by omega : z*w+i < b)).trans (normalized_bit smaller base low (by omega : z*w+i < B)).symm
    simp only [combinedSlice,cap_bit,unionWord_eq,Nat.testBit_or,Nat.testBit_shiftRight,show z*w-s+i=z*w+i-s by omega,eq]
  · simp [combinedSlice,cap_bit,small]
end PrimeFourthUniversal.Cross


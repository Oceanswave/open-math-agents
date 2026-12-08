import StrictMomentWords
import HybridUnion
import BoundedSlice
open private PrimeFourthUniversal.Cross.normalized_bit from BoundedSlice
open private PrimeFourthUniversal.Cross.clip_bit from SlicedPopulation
set_option maxHeartbeats 1500000
namespace FourthKernel.Moments
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows

def lastSlice (j k s w B off len:ℕ):ℕ:=
  capWord (unionWord ((rawLow j s w).2 >>> off) (Top.read k off len (Compact.build k B))) len

theorem last_slice_eq {j k b s w B off len:ℕ} (kp:0<k) (within:off+len≤w)
    (end_:s+off+len≤B) (short:B≤b) (base:Compact.base k=s) (cb:certified k b) (cB:certified k B):
    clippedAt (lastPart j k b s w) off len=lastSlice j k s w B off len:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small:i<len
  · have fit:off+i<w:=by omega
    have h:=(PrimeFourthUniversal.Cross.normalized_bit (q:=s+(off+i)) cb base (by omega) (by omega)).trans
      (PrimeFourthUniversal.Cross.normalized_bit (q:=s+(off+i)) cB base (by omega) (by omega)).symm
    simp only [Nat.add_sub_cancel_left] at h
    simp only [PrimeFourthUniversal.Cross.clip_bit small,lastPart,cap_bit,Nat.testBit_or,decide_eq_true fit,Bool.and_true,
      lastSlice,unionWord_eq,Nat.testBit_shiftRight,Top.read_bit _ _ _ _ kp,decide_eq_true small,Bool.true_and,h]
  · simp [clippedAt,lastSlice,cap_bit,small]

theorem slice_moment_split {x off a b k e g:ℕ} (fit:a+b≤2^k) (fa:a≤2^e) (fb:b≤2^g) (cap:a+b<4294967295):
    weightedPopulation k (a+b) (clippedAt x off (a+b))=
      weightedPopulation e a (clippedAt x off a)+a*populationAt x (off+a) b+
        weightedPopulation g b (clippedAt x (off+a) b):=by
  apply split_word_moment cap (cap_fit _ _) (cap_fit _ _) (cap_fit _ _) fit fa fb
  · intro i lo
    simp only [cap_bit,Nat.testBit_shiftRight,decide_eq_true (by omega : i<a+b),decide_eq_true lo,Bool.and_true]
  · intro i hi
    simp only [cap_bit,Nat.testBit_shiftRight,decide_eq_true (by omega : a+i<a+b),decide_eq_true hi,Bool.and_true,Nat.add_assoc]

#print axioms last_slice_eq
#print axioms slice_moment_split
end FourthKernel.Moments


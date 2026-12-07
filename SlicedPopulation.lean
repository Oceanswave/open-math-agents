import SegmentedLow
namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthWide

def clippedAt (x off len : ℕ) := capWord (x >>> off) len
def populationAt (x off len : ℕ) := ones len (clippedAt x off len)

private theorem clip_bit {x off len i : ℕ} (small : i < len) :
    (clippedAt x off len).testBit i=x.testBit (off+i) := by
  rw [clippedAt,cap_bit,Nat.testBit_shiftRight,decide_eq_true small,Bool.and_true]

theorem population_split (x off a b len nxt : ℕ) (eq : a+b=len) (atN : off+a=nxt) (reasonable : len < 4294967295) :
    populationAt x off len=populationAt x off a+populationAt x nxt b := by
  subst len;subst nxt
  unfold populationAt
  apply add_pop reasonable (cap_fit _ _) (cap_fit _ _) (cap_fit _ _)
  · intro i lo;simp only [cap_bit,Nat.testBit_shiftRight,decide_eq_true (by omega : i < a+b),decide_eq_true lo,Bool.and_true]
  · intro i lo;simp only [cap_bit,Nat.testBit_shiftRight,decide_eq_true (by omega : a+i < a+b),decide_eq_true lo,Bool.and_true,Nat.add_assoc]

theorem population_full (j k b s w : ℕ) :
    ones w (lastPart j k b s w)=populationAt (lastPart j k b s w) 0 w := by
  unfold populationAt clippedAt
  rw [Nat.shiftRight_zero]
  congr 1
  apply Nat.eq_of_testBit_eq;intro i
  rw [cap_bit]
  by_cases lo : i < w
  · simp [lo]
  · simp [lastPart,cap_bit,lo]

theorem population_slice {j k b s w width z len off : ℕ} (pos : 0 < width)
    (half : w ≤ s) (fits : s ≤ z*width) (length : len ≤ width) (within : z*width+len ≤ s+w)
    (offset : z*width-s=off) :
    populationAt (lastPart j k b s w) off len=ones len (combinedSlice j k b s width z len) := by
  subst off;unfold populationAt
  congr 1
  apply Nat.eq_of_testBit_eq;intro i
  by_cases small : i < len
  · rw [clip_bit small];exact (combinedSlice_bit pos half fits length within small).symm
  · simp [clippedAt,combinedSlice,cap_bit,small]
end PrimeFourthUniversal.Cross


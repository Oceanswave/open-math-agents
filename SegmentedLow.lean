import FirstSlices
import Chunks
namespace PrimeFourthUniversal.Cross
open PrimeFourthChunks PrimeFourthWindows PrimeFourthWide FullCountInput PrimeFourthBand

def smallShift (w d j : ℕ) (old : ℕ → ℕ) :=
  if j<d/w then 0 else
    unionWord (move w (d%w) (old (j-d/w)))
      (if d/w<j then (capWord (old (j-d/w-1)) w) >>> (w-d%w) else 0)

private theorem move_mask (w d x : ℕ) : move w d x=(x <<< d) &&& (2^w-1) := by
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases lt : i<w
  · rw [move_bit _ _ _ _ lt];simp [lt]
  · by_cases less : d<w
    · simp only [move,if_pos less,Nat.testBit_shiftLeft,cap_bit]
      by_cases di : d ≤ i <;> simp [lt,di,show ¬i-d<w-d by omega]
    · simp [move,lt,less]

private theorem smallShift_eq (w d j : ℕ) (old : ℕ → ℕ) : smallShift w d j old=shiftInto w d j old := by
  simp only [smallShift,shiftInto,unionWord_eq,move_mask,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul]

def smallMemo (w n K : ℕ) (ds : List ℕ) : List (List ℕ) :=
  ds.foldr (fun d old => List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j =>
    unionWord (readRow old k j) (if k.val=0 then 0 else smallShift w d j (readRow old (k.val-1))))
    (List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j => if k.val=0 ∧ j.val=0 then 1 else 0)

theorem smallMemo_eq (w n K : ℕ) (ds : List ℕ) : smallMemo w n K ds=memo w n K ds := by
  simp only [smallMemo,memo,unionWord_eq,smallShift_eq]

def lowSlice (w k z : ℕ) := readRow (smallMemo w (z+1) k inputs.reverse) k z

theorem lowSlice_bit {w k z i : ℕ} (pos : 0<w) (small : i<w) :
    (lowSlice w k z).testBit i=(whole inputs.reverse k).testBit (z*w+i) := by
  rw [lowSlice,smallMemo_eq,memo_exact _ _ _ _ pos (le_refl _) (by omega),chunk_correct _ pos,segment_bit]
  simp [small]

def combinedSlice (j k b s width z length : ℕ) :=
  capWord (unionWord (lowSlice width j z) ((field (fastRow (Compact.build k b)) k) >>> (z*width-s))) length

theorem combinedSlice_bit {j k b s w width z len i : ℕ} (pos : 0<width)
    (half : w ≤ s) (fits : s ≤ z*width) (length : len ≤ width) (within : z*width+len ≤ s+w) (small : i<len) :
    (combinedSlice j k b s width z len).testBit i=(lastPart j k b s w).testBit (z*width-s+i) := by
  have late : z*width-s+i < w := by omega
  have st : 0<s := by omega
  have eq := table_bit (k:=j) st half (show z*width+i<s+w by omega) (le_refl j) inputs.reverse
  change probe s (rawLow j s w) (z*width+i)=_ at eq
  simp only [probe,if_neg (show ¬z*width+i<s by omega),show z*width+i-s=z*width-s+i by omega] at eq
  rw [combinedSlice,cap_bit,unionWord_eq,Nat.testBit_or,lowSlice_bit pos (by omega),Nat.testBit_shiftRight,
    lastPart,cap_bit,Nat.testBit_or,←eq]
  simp only [decide_eq_true small,decide_eq_true late,Bool.and_true]
end PrimeFourthUniversal.Cross


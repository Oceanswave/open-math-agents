import TopWindow
namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthWide PrimeFourthBand

def bothAt (j k b lo w : ℕ) :=
  capWord (unionWord (read j (lo-Compact.base j) w (Compact.build j b))
    (read k (lo-Compact.base k) w (Compact.build k b))) w

private theorem sliced_bit {j b lo w i : ℕ} (pos : 0 < j) (base : Compact.base j ≤ lo)
    (inside : lo+w ≤ b) (fit : i < w) (cert : certified j b) :
    (read j (lo-Compact.base j) w (Compact.build j b)).testBit i =
      (PrimeFourthChunks.whole weights j).testBit (lo+i) := by
  rw [read_bit _ _ _ _ pos,decide_eq_true fit,Bool.true_and]
  have h := Cross.read_bit cert (lo+i) (by omega)
  simpa only [readWord,Nat.testBit_shiftLeft,decide_eq_true (show Compact.base j ≤ lo+i by omega),
    Bool.true_and,show lo+i-Compact.base j=lo-Compact.base j+i by omega] using h

theorem population {j k b B s w lo len off : ℕ} (jp : 0 < j) (kp : 0 < k)
    (b0 : Compact.base j ≤ lo) (b1 : Compact.base k=s) (start : s ≤ lo) (small : lo+len ≤ B) (up : B ≤ b)
    (half : w ≤ s) (end_ : lo+len ≤ s+w) (ofs : lo-s=off)
    (cj : certified j B) (ck : certified k B) (big : certified k b) :
    populationAt (lastPart j k b s w) off len=ones len (bothAt j k B lo len) := by
  subst off
  unfold populationAt
  congr 1
  apply Nat.eq_of_testBit_eq;intro i
  by_cases fit : i < len
  · have sp : 0 < s := by omega
    have low := table_bit (k:=j) sp half (show lo+i<s+w by omega) (le_refl j) FullCountInput.inputs.reverse
    change probe s (rawLow j s w) (lo+i)=_ at low
    simp only [probe,if_neg (show ¬lo+i<s by omega),show lo+i-s=lo-s+i by omega] at low
    have hi := Cross.read_bit big (lo+i) (by omega)
    simp only [readWord,b1,Nat.testBit_shiftLeft,decide_eq_true (show s ≤ lo+i by omega),
      Bool.true_and,show lo+i-s=lo-s+i by omega] at hi
    rw [clippedAt,cap_bit,Nat.testBit_shiftRight,lastPart,cap_bit,Nat.testBit_or,bothAt,cap_bit,unionWord_eq,Nat.testBit_or]
    simp only [decide_eq_true fit,decide_eq_true (show lo-s+i < w by omega),Bool.and_true,low,hi,
      sliced_bit jp b0 small fit cj,sliced_bit kp (by omega) small fit ck,FullCountInput.same]
  · simp [clippedAt,bothAt,cap_bit,fit]
end PrimeFourthUniversal.Cross.Top


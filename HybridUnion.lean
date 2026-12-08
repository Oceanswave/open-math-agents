import TopUnion
open private PrimeFourthUniversal.Cross.Top.sliced_bit from TopUnion
namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthWide PrimeFourthBand

def hybridAt (j k B lo len half : ℕ) :=
  capWord (unionWord ((rawLow j half (B-half)).2 >>> (lo-half))
    (read k (lo-Compact.base k) len (Compact.build k B))) len

theorem hybrid_eq {j k B lo len half : ℕ} (jp : 0<j) (b0 : Compact.base j ≤ lo)
    (end_ : lo+len ≤ B) (hp : 0 < half) (split : half ≤ lo) (span : B-half ≤ half) (cj : certified j B) :
    bothAt j k B lo len=hybridAt j k B lo len half := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases fit : i < len
  · have v:= table_bit (k:=j) hp span (show lo+i < half+(B-half) by omega) (le_refl j) FullCountInput.inputs.reverse
    change probe half (rawLow j half (B-half)) (lo+i)=_ at v
    simp only [probe,if_neg (show ¬lo+i<half by omega),show lo+i-half=lo-half+i by omega] at v
    simp only [bothAt,hybridAt,cap_bit,unionWord_eq,Nat.testBit_or,Nat.testBit_shiftRight,
      PrimeFourthUniversal.Cross.Top.sliced_bit jp b0 end_ fit cj,FullCountInput.same,v]
  · simp [bothAt,hybridAt,cap_bit,fit]
end PrimeFourthUniversal.Cross.Top

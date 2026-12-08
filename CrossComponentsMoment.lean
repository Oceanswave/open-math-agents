import SplitWordMoments
import CrossIndexMoment
namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand FourthKernel.Moments

theorem cross_components_moment {j k b s w E F G : ℕ} (sz : s+w=b) (sp : 0 < s) (half : w ≤ s) (end_ : b < 4294967295)
    (fit:b≤2^E) (lfit:s≤2^F) (hfit:w≤2^G) (base : Compact.base k=s) (cj : certified j b) :
    weightedPopulation E b (both j k b)=weightedPopulation F s (firstPart j s w)+s*ones w (lastPart j k b s w)+weightedPopulation G w (lastPart j k b s w) := by
  have lowbit (q : ℕ) (lt : q < b) : (readWord j b).testBit q=probe s (rawLow j s w) q := by
    rw [read_bit cj _ lt,same]
    exact (table_bit sp half (by omega) (le_refl j) inputs.reverse).symm
  have maskbit (q : ℕ) (lt : q < b) : (both j k b).testBit q=
      ((readWord j b).testBit q || (readWord k b).testBit q) := by simp [both,cap_bit,lt,Nat.testBit_or]
  have underlying : weightedPopulation E (s+w) (both j k b)=weightedPopulation F s (firstPart j s w)+s*ones w (lastPart j k b s w)+weightedPopulation G w (lastPart j k b s w) := by
    apply split_word_moment (by omega) (by rw [sz];exact cap_fit _ _) (cap_fit _ _) (cap_fit _ _) (sz ▸ fit) lfit hfit
    · intro i lo
      rw [maskbit i (by omega),lowbit i (by omega)]
      change (_ || (_ <<< Compact.base k).testBit i)=(capWord _ s).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit]
      simp [probe,lo,show ¬s ≤ i by omega]
    · intro i hi
      rw [maskbit (s+i) (by omega),lowbit (s+i) (by omega)]
      change (_ || (_ <<< Compact.base k).testBit (s+i))=(capWord _ w).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit,Nat.testBit_or]
      simp [probe,hi,show ¬s+i < s by omega]
  simpa only [sz] using underlying

#print axioms cross_components_moment
end PrimeFourthUniversal.Cross

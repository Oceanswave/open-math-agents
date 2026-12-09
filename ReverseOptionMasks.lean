import LastOptionMasks
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput FourthKernel.Tail FourthKernel.ResidueCensus Finset OMA.S_oeis_a121571

theorem wide_options_correct {r b guard:ℕ} {ss:List Shape} (fit:r<240) (bp:0<b)
    (lim:240*(b-1)+r≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
    (safe:validChain [(guard,0)] ss=true) (ready:usable guard b ss (options r)=true):
    missingWord b r=wideOptionMissing b ss (options r):=by
  rw [wide_missing_eq]
  unfold missingWord optionMissing
  rw [last_marked_as_low fit bp lim aligned safe ready]

theorem reverse_starts {r b:ℕ} (fit:r+1<240) (lim:240*(b-1)+(r+1)≤340250525752)
    (total:ones b (missingWord b r)=totals[r]!):
    (classStarts (r+1)).card+totals[r]! =
      ones b (newStarts (missingWord b r) (missingWord b (r+1)))+totals[r+1]!:=by
  have rf:r<240:=by omega
  have W:=last_exception_mask rf (by omega : 240*(b-1)+r≤340250525752) total
  have E:exceptionIndices r \ exceptionIndices (r+1)=bits (newStarts (missingWord b r) (missingWord b (r+1))):=by
    ext j
    rw [mem_sdiff,←W,mem_bits,mem_bits,new_starts_bit,mem_exception_indices]
    by_cases h:j<b
    · have v:=last_partial_missing (r:=r+1) fit lim h
      cases z:(missingWord b (r+1)).testBit j <;> simp_all
    · have zero: (missingWord b r).testBit j=false:=Nat.testBit_lt_two_pow
        ((missing_below b r).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b≤j)))
      simp only [zero,Bool.false_eq_true,false_and]
  have e:=Finset.card_sdiff_add_card (exceptionIndices (r+1)) (exceptionIndices r)
  have g:=Finset.card_sdiff_add_card (exceptionIndices r) (exceptionIndices (r+1))
  rw [Finset.union_comm] at g
  rw [←g,E,card_bits _ (by omega : b<4294967295),cardinal_for_moment _ rf,cardinal_for_moment _ fit] at e
  · rw [starts_as_difference fit];exact e
  · exact Nat.xor_lt_two_pow (missing_below b r) (lt_of_le_of_lt Nat.and_le_left (missing_below b r))
#print axioms reverse_starts
end FourthKernel.RunStatistics


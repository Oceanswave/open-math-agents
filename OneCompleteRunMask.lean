import RunBoundaryCertificate
import ShiftedRunBoundaries
namespace FourthKernel.RunStatistics
open FourthKernel.Tail FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal.Mixed PrimeFourthWide Finset OMA.S_oeis_a121571

theorem partial_missing {b r j:ℕ} (sz:r<240) (lim:240*b+r≤340250525752) (small:j<b):
    (missingWord b r).testBit j=true ↔ ¬Rep (240*j+r):=by
  have h:=low_bits (b:=b) (q:=j) (by omega) small sz (by omega)
  rw [missingWord,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true small,h]
  cases (lowWord b r).testBit j <;> decide

theorem one_complete_starts {r b:ℕ} (fit:r+1<240) (lim:240*b+(r+1)≤340250525752)
    (total:ones b (missingWord b (r+1))=totals[r+1]!):
    (classStarts (r+1)).card=ones b (newStarts (missingWord b (r+1)) (missingWord b r)):=by
  have W:=exception_mask fit lim total
  have eq:exceptionIndices (r+1) \ exceptionIndices r=bits (newStarts (missingWord b (r+1)) (missingWord b r)):=by
    ext j
    rw [mem_sdiff,←W,mem_bits,mem_bits,new_starts_bit,mem_exception_indices]
    by_cases h:j<b
    · have v:=partial_missing (r:=r) (by omega) (by omega : 240*b+r≤340250525752) h
      cases z:(missingWord b r).testBit j <;> simp_all
    · have zero: (missingWord b (r+1)).testBit j=false:=Nat.testBit_lt_two_pow
        ((missing_below b (r+1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b≤j)))
      simp only [zero,Bool.false_eq_true,false_and]
  rw [starts_as_difference fit,eq,card_bits _ (by omega : b<4294967295)]
  exact Nat.xor_lt_two_pow (missing_below b (r+1)) (lt_of_le_of_lt Nat.and_le_left (missing_below b (r+1)))

set_option maxRecDepth 48000
set_option maxHeartbeats 200000000
theorem starts89:(classStarts 89).card=251873:=by
  exact (one_complete_starts (r:=88) (b:=16777216) (by decide) (by decide) (by decide +kernel)).trans (by decide +kernel)
theorem starts153:(classStarts 153).card=251873:=by
  exact (one_complete_starts (r:=152) (b:=16777216) (by decide) (by decide) (by decide +kernel)).trans (by decide +kernel)
theorem starts234:(classStarts 234).card=251873:=(starts_translate_625 (r:=88) (by decide) (by decide)).trans starts89
#print axioms one_complete_starts
#print axioms starts153
end FourthKernel.RunStatistics


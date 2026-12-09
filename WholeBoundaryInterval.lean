import SplitBoundaryWindows
namespace FourthKernel.RunStatistics
open FourthKernel.Moments FourthKernel.Tail FourthKernel.ResidueCensus PrimeFourthWide PrimeFourthUniversal.Cross OMA.S_oeis_a121571
theorem coverage_population {b r:ℕ} (fit:r<240) (cut:240*(b-1)+r≤340250525752) (end_:340250525752<240*b+r) (small:b<4294967295):
    ones b (missingWord b r)=totals[r]!:=by
  have E:bits (missingWord b r)=exceptionIndices r:=by
    ext q
    rw [mem_bits,mem_exception_indices]
    by_cases lt:q<b
    · exact last_partial_missing fit cut lt
    · have zero: (missingWord b r).testBit q=false:=Nat.testBit_lt_two_pow
          ((missing_below b r).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b≤q)))
      simp [zero,NoePrior.upper (240*q+r) (by omega)]
  rw [←card_bits (missing_below b r) small,E,cardinal_for_moment r fit]

theorem population_origin {w b:ℕ} (fit:w<2^b):ones b w=populationAt w 0 b:=by
  unfold populationAt clippedAt
  rw [Nat.shiftRight_zero]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [cap_bit]
  by_cases h:i<b
  · simp [h]
  · simp only [decide_eq_false h,Bool.and_false]
    exact Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
theorem whole_boundary (b r t:ℕ):
    ones b (newStarts (missingWord b t) (missingWord b r))=populationAt (newStarts (missingWord b t) (missingWord b r)) 0 b:=
  population_origin (Nat.xor_lt_two_pow (missing_below b t) (lt_of_le_of_lt Nat.and_le_left (missing_below b t)))
#print axioms coverage_population
#print axioms whole_boundary
end FourthKernel.RunStatistics

import PaddedRunBands
import SoloWindowCertificates
open private PrimeFourthUniversal.Cross.clip_bit from SlicedPopulation
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
theorem population_gains {w p gap len off size:ℕ} (fit:off+size≤len):
    populationAt (gainedWord w p gap len) off size=
    ones size (newStarts (clippedAt w off size) (clippedAt p (gap+off) size)):=by
  unfold populationAt
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  by_cases h:j<size
  · rw [PrimeFourthUniversal.Cross.clip_bit h,gain_bit,new_starts_bit,PrimeFourthUniversal.Cross.clip_bit h,PrimeFourthUniversal.Cross.clip_bit h]
    simp only [show off+j<len by omega,true_and,Nat.add_assoc]
  · simp only [clippedAt,cap_bit,decide_eq_false h,Bool.and_false,new_starts_bit]
    simp

theorem whole_pop_gains (w p gap len:ℕ):
    ones len (gainedWord w p gap len)=populationAt (gainedWord w p gap len) 0 len:=by
  unfold populationAt clippedAt
  rw [Nat.shiftRight_zero,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod,
    gainedWord,Nat.mod_mod]
#print axioms population_gains
#print axioms whole_pop_gains
end FourthKernel.RunStatistics


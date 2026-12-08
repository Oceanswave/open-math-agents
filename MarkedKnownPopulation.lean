import MarkedIndexMoment
import ActualResidueValue
import FastCertifiedRows
namespace FourthKernel.Moments
open scoped Classical
open Finset FourthKernel.Tail OMA.S_oeis_a121571 PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput

theorem marked_from_count (K guard b r E:ℕ) (base:ℕ→ℕ) (at0:base 0=0) (ss:List Shape)
    (check:compatible K base 1 inputs ss=true) (valid:validChain [(guard,0)] ss=true)
    (wanted:ready K guard b r base ss=true) (hr:145≤r ∧ r≤152) (lim:240*b+r≤340250525752)
    (c:ℕ) (low:((range b).filter (fun q=>¬Rep (240*q+r))).card=c)
    (all_:c=(exceptionIndices r).card) (fit:b≤2^E):
    indexMoment r=b*(b-1)/2-weightedPopulation E b (marked b ss base r):=by
  classical
  have size:=masked_moment_size b ss base r
  have e:=word_moment (P:=fun q=>Rep (240*q+r)) (l:=0) (k:=E) (by simpa using size)
    (by simpa using fit) (by omega) (fun q qr=>by simpa using bit_matches K guard b r base at0 inputs same ss check valid wanted q qr hr (by omega))
  have sets:(range b).filter (fun q=>¬Rep (240*q+r))=exceptionIndices r:=by
    apply eq_of_subset_of_card_le _ (low.trans all_).ge
    intro q h
    simpa [exceptionIndices,exceptions] using (mem_filter.mp h).2
  rw [indexMoment,←sets]
  simpa using e

end FourthKernel.Moments


import ComplementBand41x89420
import ComplementBand41x90444
import ComplementBand41x91468
import ComplementBand41x92492
import ComplementBand41x93516
import ComplementBand41x94540
import ComplementBand41x95564
import ComplementBand41x96588
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to780896 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 715361≤q) (hi : q<780897) : ExcludesPrime (41*q) := by
  by_cases l715361 : q<723553
  · exact exclusion41x89420 prime mod (by omega) l715361
  by_cases l723553 : q<731745
  · exact exclusion41x90444 prime mod (by omega) l723553
  by_cases l731745 : q<739937
  · exact exclusion41x91468 prime mod (by omega) l731745
  by_cases l739937 : q<748129
  · exact exclusion41x92492 prime mod (by omega) l739937
  by_cases l748129 : q<756321
  · exact exclusion41x93516 prime mod (by omega) l748129
  by_cases l756321 : q<764513
  · exact exclusion41x94540 prime mod (by omega) l756321
  by_cases l764513 : q<772705
  · exact exclusion41x95564 prime mod (by omega) l764513
  exact exclusion41x96588 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand1993x250
import ComplementBand1993x1274
import ComplementBand1993x2298
import ComplementBand1993x3322
import ComplementBand1993x4346
import ComplementBand1993x5370
import ComplementBand1993x6394
import ComplementBand1993x7418
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1993to66627 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2001≤q) (hi : q<66633) : ExcludesPrime (1993*q) := by
  by_cases l2001 : q<10193
  · exact exclusion1993x250 prime mod (by omega) l2001
  by_cases l10193 : q<18385
  · exact exclusion1993x1274 prime mod (by omega) l10193
  by_cases l18385 : q<26577
  · exact exclusion1993x2298 prime mod (by omega) l18385
  by_cases l26577 : q<34769
  · exact exclusion1993x3322 prime mod (by omega) l26577
  by_cases l34769 : q<42961
  · exact exclusion1993x4346 prime mod (by omega) l34769
  by_cases l42961 : q<51153
  · exact exclusion1993x5370 prime mod (by omega) l42961
  by_cases l51153 : q<59345
  · exact exclusion1993x6394 prime mod (by omega) l51153
  exact exclusion1993x7418 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand41x48460
import ComplementBand41x49484
import ComplementBand41x50508
import ComplementBand41x51532
import ComplementBand41x52556
import ComplementBand41x53580
import ComplementBand41x54604
import ComplementBand41x55628
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to453216 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 387681≤q) (hi : q<453217) : ExcludesPrime (41*q) := by
  by_cases l387681 : q<395873
  · exact exclusion41x48460 prime mod (by omega) l387681
  by_cases l395873 : q<404065
  · exact exclusion41x49484 prime mod (by omega) l395873
  by_cases l404065 : q<412257
  · exact exclusion41x50508 prime mod (by omega) l404065
  by_cases l412257 : q<420449
  · exact exclusion41x51532 prime mod (by omega) l412257
  by_cases l420449 : q<428641
  · exact exclusion41x52556 prime mod (by omega) l420449
  by_cases l428641 : q<436833
  · exact exclusion41x53580 prime mod (by omega) l428641
  by_cases l436833 : q<445025
  · exact exclusion41x54604 prime mod (by omega) l436833
  exact exclusion41x55628 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

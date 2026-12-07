import ComplementBand41x40268
import ComplementBand41x41292
import ComplementBand41x42316
import ComplementBand41x43340
import ComplementBand41x44364
import ComplementBand41x45388
import ComplementBand41x46412
import ComplementBand41x47436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to387680 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 322145≤q) (hi : q<387681) : ExcludesPrime (41*q) := by
  by_cases l322145 : q<330337
  · exact exclusion41x40268 prime mod (by omega) l322145
  by_cases l330337 : q<338529
  · exact exclusion41x41292 prime mod (by omega) l330337
  by_cases l338529 : q<346721
  · exact exclusion41x42316 prime mod (by omega) l338529
  by_cases l346721 : q<354913
  · exact exclusion41x43340 prime mod (by omega) l346721
  by_cases l354913 : q<363105
  · exact exclusion41x44364 prime mod (by omega) l354913
  by_cases l363105 : q<371297
  · exact exclusion41x45388 prime mod (by omega) l363105
  by_cases l371297 : q<379489
  · exact exclusion41x46412 prime mod (by omega) l371297
  exact exclusion41x47436 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

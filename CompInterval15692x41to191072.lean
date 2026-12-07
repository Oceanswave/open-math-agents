import ComplementBand41x15692
import ComplementBand41x16716
import ComplementBand41x17740
import ComplementBand41x18764
import ComplementBand41x19788
import ComplementBand41x20812
import ComplementBand41x21836
import ComplementBand41x22860
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to191072 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 125537≤q) (hi : q<191073) : ExcludesPrime (41*q) := by
  by_cases l125537 : q<133729
  · exact exclusion41x15692 prime mod (by omega) l125537
  by_cases l133729 : q<141921
  · exact exclusion41x16716 prime mod (by omega) l133729
  by_cases l141921 : q<150113
  · exact exclusion41x17740 prime mod (by omega) l141921
  by_cases l150113 : q<158305
  · exact exclusion41x18764 prime mod (by omega) l150113
  by_cases l158305 : q<166497
  · exact exclusion41x19788 prime mod (by omega) l158305
  by_cases l166497 : q<174689
  · exact exclusion41x20812 prime mod (by omega) l166497
  by_cases l174689 : q<182881
  · exact exclusion41x21836 prime mod (by omega) l174689
  exact exclusion41x22860 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

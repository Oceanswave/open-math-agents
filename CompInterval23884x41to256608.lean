import ComplementBand41x23884
import ComplementBand41x24908
import ComplementBand41x25932
import ComplementBand41x26956
import ComplementBand41x27980
import ComplementBand41x29004
import ComplementBand41x30028
import ComplementBand41x31052
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to256608 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 191073≤q) (hi : q<256609) : ExcludesPrime (41*q) := by
  by_cases l191073 : q<199265
  · exact exclusion41x23884 prime mod (by omega) l191073
  by_cases l199265 : q<207457
  · exact exclusion41x24908 prime mod (by omega) l199265
  by_cases l207457 : q<215649
  · exact exclusion41x25932 prime mod (by omega) l207457
  by_cases l215649 : q<223841
  · exact exclusion41x26956 prime mod (by omega) l215649
  by_cases l223841 : q<232033
  · exact exclusion41x27980 prime mod (by omega) l223841
  by_cases l232033 : q<240225
  · exact exclusion41x29004 prime mod (by omega) l232033
  by_cases l240225 : q<248417
  · exact exclusion41x30028 prime mod (by omega) l240225
  exact exclusion41x31052 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

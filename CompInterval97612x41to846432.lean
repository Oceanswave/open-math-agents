import ComplementBand41x97612
import ComplementBand41x98636
import ComplementBand41x99660
import ComplementBand41x100684
import ComplementBand41x101708
import ComplementBand41x102732
import ComplementBand41x103756
import ComplementBand41x104780
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to846432 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 780897≤q) (hi : q<846433) : ExcludesPrime (41*q) := by
  by_cases l780897 : q<789089
  · exact exclusion41x97612 prime mod (by omega) l780897
  by_cases l789089 : q<797281
  · exact exclusion41x98636 prime mod (by omega) l789089
  by_cases l797281 : q<805473
  · exact exclusion41x99660 prime mod (by omega) l797281
  by_cases l805473 : q<813665
  · exact exclusion41x100684 prime mod (by omega) l805473
  by_cases l813665 : q<821857
  · exact exclusion41x101708 prime mod (by omega) l813665
  by_cases l821857 : q<830049
  · exact exclusion41x102732 prime mod (by omega) l821857
  by_cases l830049 : q<838241
  · exact exclusion41x103756 prime mod (by omega) l830049
  exact exclusion41x104780 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand41x105804
import ComplementBand41x106828
import ComplementBand41x107852
import ComplementBand41x108876
import ComplementBand41x109900
import ComplementBand41x110924
import ComplementBand41x111948
import ComplementBand41x112972
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to911968 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 846433≤q) (hi : q<911969) : ExcludesPrime (41*q) := by
  by_cases l846433 : q<854625
  · exact exclusion41x105804 prime mod (by omega) l846433
  by_cases l854625 : q<862817
  · exact exclusion41x106828 prime mod (by omega) l854625
  by_cases l862817 : q<871009
  · exact exclusion41x107852 prime mod (by omega) l862817
  by_cases l871009 : q<879201
  · exact exclusion41x108876 prime mod (by omega) l871009
  by_cases l879201 : q<887393
  · exact exclusion41x109900 prime mod (by omega) l879201
  by_cases l887393 : q<895585
  · exact exclusion41x110924 prime mod (by omega) l887393
  by_cases l895585 : q<903777
  · exact exclusion41x111948 prime mod (by omega) l895585
  exact exclusion41x112972 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

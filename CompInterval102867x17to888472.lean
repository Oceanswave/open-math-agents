import ComplementBand17x102867
import ComplementBand17x103891
import ComplementBand17x104915
import ComplementBand17x105939
import ComplementBand17x106963
import ComplementBand17x107987
import ComplementBand17x109011
import ComplementBand17x110035
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to888472 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 822937≤q) (hi : q<888473) : ExcludesPrime (17*q) := by
  by_cases l822937 : q<831129
  · exact exclusion17x102867 prime mod (by omega) l822937
  by_cases l831129 : q<839321
  · exact exclusion17x103891 prime mod (by omega) l831129
  by_cases l839321 : q<847513
  · exact exclusion17x104915 prime mod (by omega) l839321
  by_cases l847513 : q<855705
  · exact exclusion17x105939 prime mod (by omega) l847513
  by_cases l855705 : q<863897
  · exact exclusion17x106963 prime mod (by omega) l855705
  by_cases l863897 : q<872089
  · exact exclusion17x107987 prime mod (by omega) l863897
  by_cases l872089 : q<880281
  · exact exclusion17x109011 prime mod (by omega) l872089
  exact exclusion17x110035 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

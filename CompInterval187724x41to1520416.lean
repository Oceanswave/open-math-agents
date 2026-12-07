import ComplementBand41x187724q256
import ComplementBand41x187980q256
import ComplementBand41x188236q256
import ComplementBand41x188492q256
import ComplementBand41x188748q256
import ComplementBand41x189004q256
import ComplementBand41x189260q256
import ComplementBand41x189516q256
import ComplementBand41x189772q256
import ComplementBand41x190028q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1520416 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1501793≤q) (hi : q<1520417) : ExcludesPrime (41*q) := by
  by_cases l1501793 : q<1503841
  · exact exclusion41x187724q256 prime mod (by omega) l1501793
  by_cases l1503841 : q<1505889
  · exact exclusion41x187980q256 prime mod (by omega) l1503841
  by_cases l1505889 : q<1507937
  · exact exclusion41x188236q256 prime mod (by omega) l1505889
  by_cases l1507937 : q<1509985
  · exact exclusion41x188492q256 prime mod (by omega) l1507937
  by_cases l1509985 : q<1512033
  · exact exclusion41x188748q256 prime mod (by omega) l1509985
  by_cases l1512033 : q<1514081
  · exact exclusion41x189004q256 prime mod (by omega) l1512033
  by_cases l1514081 : q<1516129
  · exact exclusion41x189260q256 prime mod (by omega) l1514081
  by_cases l1516129 : q<1518177
  · exact exclusion41x189516q256 prime mod (by omega) l1516129
  by_cases l1518177 : q<1520225
  · exact exclusion41x189772q256 prime mod (by omega) l1518177
  exact exclusion41x190028q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

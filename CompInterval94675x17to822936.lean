import ComplementBand17x94675
import ComplementBand17x95699
import ComplementBand17x96723
import ComplementBand17x97747
import ComplementBand17x98771
import ComplementBand17x99795
import ComplementBand17x100819
import ComplementBand17x101843
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to822936 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 757401≤q) (hi : q<822937) : ExcludesPrime (17*q) := by
  by_cases l757401 : q<765593
  · exact exclusion17x94675 prime mod (by omega) l757401
  by_cases l765593 : q<773785
  · exact exclusion17x95699 prime mod (by omega) l765593
  by_cases l773785 : q<781977
  · exact exclusion17x96723 prime mod (by omega) l773785
  by_cases l781977 : q<790169
  · exact exclusion17x97747 prime mod (by omega) l781977
  by_cases l790169 : q<798361
  · exact exclusion17x98771 prime mod (by omega) l790169
  by_cases l798361 : q<806553
  · exact exclusion17x99795 prime mod (by omega) l798361
  by_cases l806553 : q<814745
  · exact exclusion17x100819 prime mod (by omega) l806553
  exact exclusion17x101843 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

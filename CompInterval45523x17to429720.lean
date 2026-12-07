import ComplementBand17x45523
import ComplementBand17x46547
import ComplementBand17x47571
import ComplementBand17x48595
import ComplementBand17x49619
import ComplementBand17x50643
import ComplementBand17x51667
import ComplementBand17x52691
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to429720 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 364185≤q) (hi : q<429721) : ExcludesPrime (17*q) := by
  by_cases l364185 : q<372377
  · exact exclusion17x45523 prime mod (by omega) l364185
  by_cases l372377 : q<380569
  · exact exclusion17x46547 prime mod (by omega) l372377
  by_cases l380569 : q<388761
  · exact exclusion17x47571 prime mod (by omega) l380569
  by_cases l388761 : q<396953
  · exact exclusion17x48595 prime mod (by omega) l388761
  by_cases l396953 : q<405145
  · exact exclusion17x49619 prime mod (by omega) l396953
  by_cases l405145 : q<413337
  · exact exclusion17x50643 prime mod (by omega) l405145
  by_cases l413337 : q<421529
  · exact exclusion17x51667 prime mod (by omega) l413337
  exact exclusion17x52691 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

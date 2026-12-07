import ComplementBand17x53715
import ComplementBand17x54739
import ComplementBand17x55763
import ComplementBand17x56787
import ComplementBand17x57811
import ComplementBand17x58835
import ComplementBand17x59859
import ComplementBand17x60883
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to495256 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 429721≤q) (hi : q<495257) : ExcludesPrime (17*q) := by
  by_cases l429721 : q<437913
  · exact exclusion17x53715 prime mod (by omega) l429721
  by_cases l437913 : q<446105
  · exact exclusion17x54739 prime mod (by omega) l437913
  by_cases l446105 : q<454297
  · exact exclusion17x55763 prime mod (by omega) l446105
  by_cases l454297 : q<462489
  · exact exclusion17x56787 prime mod (by omega) l454297
  by_cases l462489 : q<470681
  · exact exclusion17x57811 prime mod (by omega) l462489
  by_cases l470681 : q<478873
  · exact exclusion17x58835 prime mod (by omega) l470681
  by_cases l478873 : q<487065
  · exact exclusion17x59859 prime mod (by omega) l478873
  exact exclusion17x60883 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

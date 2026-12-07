import ComplementBand17x70099
import ComplementBand17x71123
import ComplementBand17x72147
import ComplementBand17x73171
import ComplementBand17x74195
import ComplementBand17x75219
import ComplementBand17x76243
import ComplementBand17x77267
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to626328 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 560793≤q) (hi : q<626329) : ExcludesPrime (17*q) := by
  by_cases l560793 : q<568985
  · exact exclusion17x70099 prime mod (by omega) l560793
  by_cases l568985 : q<577177
  · exact exclusion17x71123 prime mod (by omega) l568985
  by_cases l577177 : q<585369
  · exact exclusion17x72147 prime mod (by omega) l577177
  by_cases l585369 : q<593561
  · exact exclusion17x73171 prime mod (by omega) l585369
  by_cases l593561 : q<601753
  · exact exclusion17x74195 prime mod (by omega) l593561
  by_cases l601753 : q<609945
  · exact exclusion17x75219 prime mod (by omega) l601753
  by_cases l609945 : q<618137
  · exact exclusion17x76243 prime mod (by omega) l609945
  exact exclusion17x77267 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

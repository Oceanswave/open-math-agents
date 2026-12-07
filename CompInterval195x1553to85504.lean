import ComplementBand1553x195
import ComplementBand1553x1219
import ComplementBand1553x2243
import ComplementBand1553x3267
import ComplementBand1553x4291
import ComplementBand1553x5315
import ComplementBand1553x6339
import ComplementBand1553x7363
import ComplementBand1553x8387
import ComplementBand1553x9411
import ComplementBand1553x10435
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1553to85504 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1561≤q) (hi : q<85505) : ExcludesPrime (1553*q) := by
  by_cases l1561 : q<9753
  · exact exclusion1553x195 prime mod (by omega) l1561
  by_cases l9753 : q<17945
  · exact exclusion1553x1219 prime mod (by omega) l9753
  by_cases l17945 : q<26137
  · exact exclusion1553x2243 prime mod (by omega) l17945
  by_cases l26137 : q<34329
  · exact exclusion1553x3267 prime mod (by omega) l26137
  by_cases l34329 : q<42521
  · exact exclusion1553x4291 prime mod (by omega) l34329
  by_cases l42521 : q<50713
  · exact exclusion1553x5315 prime mod (by omega) l42521
  by_cases l50713 : q<58905
  · exact exclusion1553x6339 prime mod (by omega) l50713
  by_cases l58905 : q<67097
  · exact exclusion1553x7363 prime mod (by omega) l58905
  by_cases l67097 : q<75289
  · exact exclusion1553x8387 prime mod (by omega) l67097
  by_cases l75289 : q<83481
  · exact exclusion1553x9411 prime mod (by omega) l75289
  exact exclusion1553x10435 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

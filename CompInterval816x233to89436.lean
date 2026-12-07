import ComplementBand233x816
import ComplementBand233x1840
import ComplementBand233x2864
import ComplementBand233x3888
import ComplementBand233x4912
import ComplementBand233x5936
import ComplementBand233x6960
import ComplementBand233x7984
import ComplementBand233x9008
import ComplementBand233x10032
import ComplementBand233x11056
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through233to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6529≤q) (hi : q<89441) : ExcludesPrime (233*q) := by
  by_cases l6529 : q<14721
  · exact exclusion233x816 prime mod (by omega) l6529
  by_cases l14721 : q<22913
  · exact exclusion233x1840 prime mod (by omega) l14721
  by_cases l22913 : q<31105
  · exact exclusion233x2864 prime mod (by omega) l22913
  by_cases l31105 : q<39297
  · exact exclusion233x3888 prime mod (by omega) l31105
  by_cases l39297 : q<47489
  · exact exclusion233x4912 prime mod (by omega) l39297
  by_cases l47489 : q<55681
  · exact exclusion233x5936 prime mod (by omega) l47489
  by_cases l55681 : q<63873
  · exact exclusion233x6960 prime mod (by omega) l55681
  by_cases l63873 : q<72065
  · exact exclusion233x7984 prime mod (by omega) l63873
  by_cases l72065 : q<80257
  · exact exclusion233x9008 prime mod (by omega) l72065
  by_cases l80257 : q<88449
  · exact exclusion233x10032 prime mod (by omega) l80257
  exact exclusion233x11056 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

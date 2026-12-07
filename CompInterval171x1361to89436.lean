import ComplementBand1361x171
import ComplementBand1361x1195
import ComplementBand1361x2219
import ComplementBand1361x3243
import ComplementBand1361x4267
import ComplementBand1361x5291
import ComplementBand1361x6315
import ComplementBand1361x7339
import ComplementBand1361x8363
import ComplementBand1361x9387
import ComplementBand1361x10411
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1361to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1369≤q) (hi : q<89441) : ExcludesPrime (1361*q) := by
  by_cases l1369 : q<9561
  · exact exclusion1361x171 prime mod (by omega) l1369
  by_cases l9561 : q<17753
  · exact exclusion1361x1195 prime mod (by omega) l9561
  by_cases l17753 : q<25945
  · exact exclusion1361x2219 prime mod (by omega) l17753
  by_cases l25945 : q<34137
  · exact exclusion1361x3243 prime mod (by omega) l25945
  by_cases l34137 : q<42329
  · exact exclusion1361x4267 prime mod (by omega) l34137
  by_cases l42329 : q<50521
  · exact exclusion1361x5291 prime mod (by omega) l42329
  by_cases l50521 : q<58713
  · exact exclusion1361x6315 prime mod (by omega) l50521
  by_cases l58713 : q<66905
  · exact exclusion1361x7339 prime mod (by omega) l58713
  by_cases l66905 : q<75097
  · exact exclusion1361x8363 prime mod (by omega) l66905
  by_cases l75097 : q<83289
  · exact exclusion1361x9387 prime mod (by omega) l75097
  exact exclusion1361x10411 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand881x216
import ComplementBand881x1240
import ComplementBand881x2264
import ComplementBand881x3288
import ComplementBand881x4312
import ComplementBand881x5336
import ComplementBand881x6360
import ComplementBand881x7384
import ComplementBand881x8408
import ComplementBand881x9432
import ComplementBand881x10456
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through881to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1729≤q) (hi : q<89441) : ExcludesPrime (881*q) := by
  by_cases l1729 : q<9921
  · exact exclusion881x216 prime mod (by omega) l1729
  by_cases l9921 : q<18113
  · exact exclusion881x1240 prime mod (by omega) l9921
  by_cases l18113 : q<26305
  · exact exclusion881x2264 prime mod (by omega) l18113
  by_cases l26305 : q<34497
  · exact exclusion881x3288 prime mod (by omega) l26305
  by_cases l34497 : q<42689
  · exact exclusion881x4312 prime mod (by omega) l34497
  by_cases l42689 : q<50881
  · exact exclusion881x5336 prime mod (by omega) l42689
  by_cases l50881 : q<59073
  · exact exclusion881x6360 prime mod (by omega) l50881
  by_cases l59073 : q<67265
  · exact exclusion881x7384 prime mod (by omega) l59073
  by_cases l67265 : q<75457
  · exact exclusion881x8408 prime mod (by omega) l67265
  by_cases l75457 : q<83649
  · exact exclusion881x9432 prime mod (by omega) l75457
  exact exclusion881x10456 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

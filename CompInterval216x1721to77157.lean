import ComplementBand1721x216
import ComplementBand1721x1240
import ComplementBand1721x2264
import ComplementBand1721x3288
import ComplementBand1721x4312
import ComplementBand1721x5336
import ComplementBand1721x6360
import ComplementBand1721x7384
import ComplementBand1721x8408
import ComplementBand1721x9432
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1721to77157 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1729≤q) (hi : q<77161) : ExcludesPrime (1721*q) := by
  by_cases l1729 : q<9921
  · exact exclusion1721x216 prime mod (by omega) l1729
  by_cases l9921 : q<18113
  · exact exclusion1721x1240 prime mod (by omega) l9921
  by_cases l18113 : q<26305
  · exact exclusion1721x2264 prime mod (by omega) l18113
  by_cases l26305 : q<34497
  · exact exclusion1721x3288 prime mod (by omega) l26305
  by_cases l34497 : q<42689
  · exact exclusion1721x4312 prime mod (by omega) l34497
  by_cases l42689 : q<50881
  · exact exclusion1721x5336 prime mod (by omega) l42689
  by_cases l50881 : q<59073
  · exact exclusion1721x6360 prime mod (by omega) l50881
  by_cases l59073 : q<67265
  · exact exclusion1721x7384 prime mod (by omega) l59073
  by_cases l67265 : q<75457
  · exact exclusion1721x8408 prime mod (by omega) l67265
  exact exclusion1721x9432 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

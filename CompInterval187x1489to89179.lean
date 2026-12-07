import ComplementBand1489x187
import ComplementBand1489x1211
import ComplementBand1489x2235
import ComplementBand1489x3259
import ComplementBand1489x4283
import ComplementBand1489x5307
import ComplementBand1489x6331
import ComplementBand1489x7355
import ComplementBand1489x8379
import ComplementBand1489x9403
import ComplementBand1489x10427
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1489to89179 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1497≤q) (hi : q<89185) : ExcludesPrime (1489*q) := by
  by_cases l1497 : q<9689
  · exact exclusion1489x187 prime mod (by omega) l1497
  by_cases l9689 : q<17881
  · exact exclusion1489x1211 prime mod (by omega) l9689
  by_cases l17881 : q<26073
  · exact exclusion1489x2235 prime mod (by omega) l17881
  by_cases l26073 : q<34265
  · exact exclusion1489x3259 prime mod (by omega) l26073
  by_cases l34265 : q<42457
  · exact exclusion1489x4283 prime mod (by omega) l34265
  by_cases l42457 : q<50649
  · exact exclusion1489x5307 prime mod (by omega) l42457
  by_cases l50649 : q<58841
  · exact exclusion1489x6331 prime mod (by omega) l50649
  by_cases l58841 : q<67033
  · exact exclusion1489x7355 prime mod (by omega) l58841
  by_cases l67033 : q<75225
  · exact exclusion1489x8379 prime mod (by omega) l67033
  by_cases l75225 : q<83417
  · exact exclusion1489x9403 prime mod (by omega) l75225
  exact exclusion1489x10427 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

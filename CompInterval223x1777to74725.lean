import ComplementBand1777x223
import ComplementBand1777x1247
import ComplementBand1777x2271
import ComplementBand1777x3295
import ComplementBand1777x4319
import ComplementBand1777x5343
import ComplementBand1777x6367
import ComplementBand1777x7391
import ComplementBand1777x8415
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1777to74725 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1785≤q) (hi : q<74729) : ExcludesPrime (1777*q) := by
  by_cases l1785 : q<9977
  · exact exclusion1777x223 prime mod (by omega) l1785
  by_cases l9977 : q<18169
  · exact exclusion1777x1247 prime mod (by omega) l9977
  by_cases l18169 : q<26361
  · exact exclusion1777x2271 prime mod (by omega) l18169
  by_cases l26361 : q<34553
  · exact exclusion1777x3295 prime mod (by omega) l26361
  by_cases l34553 : q<42745
  · exact exclusion1777x4319 prime mod (by omega) l34553
  by_cases l42745 : q<50937
  · exact exclusion1777x5343 prime mod (by omega) l42745
  by_cases l50937 : q<59129
  · exact exclusion1777x6367 prime mod (by omega) l50937
  by_cases l59129 : q<67321
  · exact exclusion1777x7391 prime mod (by omega) l59129
  exact exclusion1777x8415 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

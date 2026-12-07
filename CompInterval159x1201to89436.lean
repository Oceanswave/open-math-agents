import ComplementBand1201x159
import ComplementBand1201x1183
import ComplementBand1201x2207
import ComplementBand1201x3231
import ComplementBand1201x4255
import ComplementBand1201x5279
import ComplementBand1201x6303
import ComplementBand1201x7327
import ComplementBand1201x8351
import ComplementBand1201x9375
import ComplementBand1201x10399
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1201to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1273≤q) (hi : q<89441) : ExcludesPrime (1201*q) := by
  by_cases l1273 : q<9465
  · exact exclusion1201x159 prime mod (by omega) l1273
  by_cases l9465 : q<17657
  · exact exclusion1201x1183 prime mod (by omega) l9465
  by_cases l17657 : q<25849
  · exact exclusion1201x2207 prime mod (by omega) l17657
  by_cases l25849 : q<34041
  · exact exclusion1201x3231 prime mod (by omega) l25849
  by_cases l34041 : q<42233
  · exact exclusion1201x4255 prime mod (by omega) l34041
  by_cases l42233 : q<50425
  · exact exclusion1201x5279 prime mod (by omega) l42233
  by_cases l50425 : q<58617
  · exact exclusion1201x6303 prime mod (by omega) l50425
  by_cases l58617 : q<66809
  · exact exclusion1201x7327 prime mod (by omega) l58617
  by_cases l66809 : q<75001
  · exact exclusion1201x8351 prime mod (by omega) l66809
  by_cases l75001 : q<83193
  · exact exclusion1201x9375 prime mod (by omega) l75001
  exact exclusion1201x10399 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

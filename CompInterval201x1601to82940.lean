import ComplementBand1601x201
import ComplementBand1601x1225
import ComplementBand1601x2249
import ComplementBand1601x3273
import ComplementBand1601x4297
import ComplementBand1601x5321
import ComplementBand1601x6345
import ComplementBand1601x7369
import ComplementBand1601x8393
import ComplementBand1601x9417
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1601to82940 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1609≤q) (hi : q<82945) : ExcludesPrime (1601*q) := by
  by_cases l1609 : q<9801
  · exact exclusion1601x201 prime mod (by omega) l1609
  by_cases l9801 : q<17993
  · exact exclusion1601x1225 prime mod (by omega) l9801
  by_cases l17993 : q<26185
  · exact exclusion1601x2249 prime mod (by omega) l17993
  by_cases l26185 : q<34377
  · exact exclusion1601x3273 prime mod (by omega) l26185
  by_cases l34377 : q<42569
  · exact exclusion1601x4297 prime mod (by omega) l34377
  by_cases l42569 : q<50761
  · exact exclusion1601x5321 prime mod (by omega) l42569
  by_cases l50761 : q<58953
  · exact exclusion1601x6345 prime mod (by omega) l50761
  by_cases l58953 : q<67145
  · exact exclusion1601x7369 prime mod (by omega) l58953
  by_cases l67145 : q<75337
  · exact exclusion1601x8393 prime mod (by omega) l67145
  exact exclusion1601x9417 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

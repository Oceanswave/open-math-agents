import ComplementBand1609x202
import ComplementBand1609x1226
import ComplementBand1609x2250
import ComplementBand1609x3274
import ComplementBand1609x4298
import ComplementBand1609x5322
import ComplementBand1609x6346
import ComplementBand1609x7370
import ComplementBand1609x8394
import ComplementBand1609x9418
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1609to82528 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1617≤q) (hi : q<82529) : ExcludesPrime (1609*q) := by
  by_cases l1617 : q<9809
  · exact exclusion1609x202 prime mod (by omega) l1617
  by_cases l9809 : q<18001
  · exact exclusion1609x1226 prime mod (by omega) l9809
  by_cases l18001 : q<26193
  · exact exclusion1609x2250 prime mod (by omega) l18001
  by_cases l26193 : q<34385
  · exact exclusion1609x3274 prime mod (by omega) l26193
  by_cases l34385 : q<42577
  · exact exclusion1609x4298 prime mod (by omega) l34385
  by_cases l42577 : q<50769
  · exact exclusion1609x5322 prime mod (by omega) l42577
  by_cases l50769 : q<58961
  · exact exclusion1609x6346 prime mod (by omega) l50769
  by_cases l58961 : q<67153
  · exact exclusion1609x7370 prime mod (by omega) l58961
  by_cases l67153 : q<75345
  · exact exclusion1609x8394 prime mod (by omega) l67153
  exact exclusion1609x9418 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

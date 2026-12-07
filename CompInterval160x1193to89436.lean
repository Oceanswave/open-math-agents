import ComplementBand1193x160
import ComplementBand1193x1184
import ComplementBand1193x2208
import ComplementBand1193x3232
import ComplementBand1193x4256
import ComplementBand1193x5280
import ComplementBand1193x6304
import ComplementBand1193x7328
import ComplementBand1193x8352
import ComplementBand1193x9376
import ComplementBand1193x10400
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1193to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1281≤q) (hi : q<89441) : ExcludesPrime (1193*q) := by
  by_cases l1281 : q<9473
  · exact exclusion1193x160 prime mod (by omega) l1281
  by_cases l9473 : q<17665
  · exact exclusion1193x1184 prime mod (by omega) l9473
  by_cases l17665 : q<25857
  · exact exclusion1193x2208 prime mod (by omega) l17665
  by_cases l25857 : q<34049
  · exact exclusion1193x3232 prime mod (by omega) l25857
  by_cases l34049 : q<42241
  · exact exclusion1193x4256 prime mod (by omega) l34049
  by_cases l42241 : q<50433
  · exact exclusion1193x5280 prime mod (by omega) l42241
  by_cases l50433 : q<58625
  · exact exclusion1193x6304 prime mod (by omega) l50433
  by_cases l58625 : q<66817
  · exact exclusion1193x7328 prime mod (by omega) l58625
  by_cases l66817 : q<75009
  · exact exclusion1193x8352 prime mod (by omega) l66817
  by_cases l75009 : q<83201
  · exact exclusion1193x9376 prime mod (by omega) l75009
  exact exclusion1193x10400 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

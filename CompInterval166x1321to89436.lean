import ComplementBand1321x166
import ComplementBand1321x1190
import ComplementBand1321x2214
import ComplementBand1321x3238
import ComplementBand1321x4262
import ComplementBand1321x5286
import ComplementBand1321x6310
import ComplementBand1321x7334
import ComplementBand1321x8358
import ComplementBand1321x9382
import ComplementBand1321x10406
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1321to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1329≤q) (hi : q<89441) : ExcludesPrime (1321*q) := by
  by_cases l1329 : q<9521
  · exact exclusion1321x166 prime mod (by omega) l1329
  by_cases l9521 : q<17713
  · exact exclusion1321x1190 prime mod (by omega) l9521
  by_cases l17713 : q<25905
  · exact exclusion1321x2214 prime mod (by omega) l17713
  by_cases l25905 : q<34097
  · exact exclusion1321x3238 prime mod (by omega) l25905
  by_cases l34097 : q<42289
  · exact exclusion1321x4262 prime mod (by omega) l34097
  by_cases l42289 : q<50481
  · exact exclusion1321x5286 prime mod (by omega) l42289
  by_cases l50481 : q<58673
  · exact exclusion1321x6310 prime mod (by omega) l50481
  by_cases l58673 : q<66865
  · exact exclusion1321x7334 prime mod (by omega) l58673
  by_cases l66865 : q<75057
  · exact exclusion1321x8358 prime mod (by omega) l66865
  by_cases l75057 : q<83249
  · exact exclusion1321x9382 prime mod (by omega) l75057
  exact exclusion1321x10406 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

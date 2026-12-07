import ComplementBand433x439
import ComplementBand433x1463
import ComplementBand433x2487
import ComplementBand433x3511
import ComplementBand433x4535
import ComplementBand433x5559
import ComplementBand433x6583
import ComplementBand433x7607
import ComplementBand433x8631
import ComplementBand433x9655
import ComplementBand433x10679
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through433to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 3513≤q) (hi : q<89441) : ExcludesPrime (433*q) := by
  by_cases l3513 : q<11705
  · exact exclusion433x439 prime mod (by omega) l3513
  by_cases l11705 : q<19897
  · exact exclusion433x1463 prime mod (by omega) l11705
  by_cases l19897 : q<28089
  · exact exclusion433x2487 prime mod (by omega) l19897
  by_cases l28089 : q<36281
  · exact exclusion433x3511 prime mod (by omega) l28089
  by_cases l36281 : q<44473
  · exact exclusion433x4535 prime mod (by omega) l36281
  by_cases l44473 : q<52665
  · exact exclusion433x5559 prime mod (by omega) l44473
  by_cases l52665 : q<60857
  · exact exclusion433x6583 prime mod (by omega) l52665
  by_cases l60857 : q<69049
  · exact exclusion433x7607 prime mod (by omega) l60857
  by_cases l69049 : q<77241
  · exact exclusion433x8631 prime mod (by omega) l69049
  by_cases l77241 : q<85433
  · exact exclusion433x9655 prime mod (by omega) l77241
  exact exclusion433x10679 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

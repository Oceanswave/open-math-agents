import ComplementBand449x424
import ComplementBand449x1448
import ComplementBand449x2472
import ComplementBand449x3496
import ComplementBand449x4520
import ComplementBand449x5544
import ComplementBand449x6568
import ComplementBand449x7592
import ComplementBand449x8616
import ComplementBand449x9640
import ComplementBand449x10664
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through449to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 3393≤q) (hi : q<89441) : ExcludesPrime (449*q) := by
  by_cases l3393 : q<11585
  · exact exclusion449x424 prime mod (by omega) l3393
  by_cases l11585 : q<19777
  · exact exclusion449x1448 prime mod (by omega) l11585
  by_cases l19777 : q<27969
  · exact exclusion449x2472 prime mod (by omega) l19777
  by_cases l27969 : q<36161
  · exact exclusion449x3496 prime mod (by omega) l27969
  by_cases l36161 : q<44353
  · exact exclusion449x4520 prime mod (by omega) l36161
  by_cases l44353 : q<52545
  · exact exclusion449x5544 prime mod (by omega) l44353
  by_cases l52545 : q<60737
  · exact exclusion449x6568 prime mod (by omega) l52545
  by_cases l60737 : q<68929
  · exact exclusion449x7592 prime mod (by omega) l60737
  by_cases l68929 : q<77121
  · exact exclusion449x8616 prime mod (by omega) l68929
  by_cases l77121 : q<85313
  · exact exclusion449x9640 prime mod (by omega) l77121
  exact exclusion449x10664 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand41x122188
import ComplementBand41x123212
import ComplementBand41x124236
import ComplementBand41x125260
import ComplementBand41x126284
import ComplementBand41x127308
import ComplementBand41x128332
import ComplementBand41x129356
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1043040 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 977505≤q) (hi : q<1043041) : ExcludesPrime (41*q) := by
  by_cases l977505 : q<985697
  · exact exclusion41x122188 prime mod (by omega) l977505
  by_cases l985697 : q<993889
  · exact exclusion41x123212 prime mod (by omega) l985697
  by_cases l993889 : q<1002081
  · exact exclusion41x124236 prime mod (by omega) l993889
  by_cases l1002081 : q<1010273
  · exact exclusion41x125260 prime mod (by omega) l1002081
  by_cases l1010273 : q<1018465
  · exact exclusion41x126284 prime mod (by omega) l1010273
  by_cases l1018465 : q<1026657
  · exact exclusion41x127308 prime mod (by omega) l1018465
  by_cases l1026657 : q<1034849
  · exact exclusion41x128332 prime mod (by omega) l1026657
  exact exclusion41x129356 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

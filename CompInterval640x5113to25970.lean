import ComplementBand5113x640
import ComplementBand5113x1664
import ComplementBand5113x2688
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5113to25970 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5121≤q) (hi : q<25977) : ExcludesPrime (5113*q) := by
  by_cases l5121 : q<13313
  · exact exclusion5113x640 prime mod (by omega) l5121
  by_cases l13313 : q<21505
  · exact exclusion5113x1664 prime mod (by omega) l13313
  exact exclusion5113x2688 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand5281x661
import ComplementBand5281x1685
import ComplementBand5281x2709
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5281to25144 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5289≤q) (hi : q<25145) : ExcludesPrime (5281*q) := by
  by_cases l5289 : q<13481
  · exact exclusion5281x661 prime mod (by omega) l5289
  by_cases l13481 : q<21673
  · exact exclusion5281x1685 prime mod (by omega) l13481
  exact exclusion5281x2709 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

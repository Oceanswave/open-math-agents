import ComplementBand5393x675
import ComplementBand5393x1699
import ComplementBand5393x2723
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5393to24622 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5401≤q) (hi : q<24625) : ExcludesPrime (5393*q) := by
  by_cases l5401 : q<13593
  · exact exclusion5393x675 prime mod (by omega) l5401
  by_cases l13593 : q<21785
  · exact exclusion5393x1699 prime mod (by omega) l13593
  exact exclusion5393x2723 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

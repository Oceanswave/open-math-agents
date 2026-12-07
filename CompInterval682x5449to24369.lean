import ComplementBand5449x682
import ComplementBand5449x1706
import ComplementBand5449x2730
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5449to24369 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5457≤q) (hi : q<24377) : ExcludesPrime (5449*q) := by
  by_cases l5457 : q<13649
  · exact exclusion5449x682 prime mod (by omega) l5457
  by_cases l13649 : q<21841
  · exact exclusion5449x1706 prime mod (by omega) l13649
  exact exclusion5449x2730 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

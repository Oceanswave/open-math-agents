import ComplementBand5441x681
import ComplementBand5441x1705
import ComplementBand5441x2729
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5441to24405 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5449≤q) (hi : q<24409) : ExcludesPrime (5441*q) := by
  by_cases l5449 : q<13641
  · exact exclusion5441x681 prime mod (by omega) l5449
  by_cases l13641 : q<21833
  · exact exclusion5441x1705 prime mod (by omega) l13641
  exact exclusion5441x2729 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

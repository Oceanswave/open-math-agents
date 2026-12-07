import ComplementBand5641x706
import ComplementBand5641x1730
import ComplementBand5641x2754
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5641to23539 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5649≤q) (hi : q<23545) : ExcludesPrime (5641*q) := by
  by_cases l5649 : q<13841
  · exact exclusion5641x706 prime mod (by omega) l5649
  by_cases l13841 : q<22033
  · exact exclusion5641x1730 prime mod (by omega) l13841
  exact exclusion5641x2754 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

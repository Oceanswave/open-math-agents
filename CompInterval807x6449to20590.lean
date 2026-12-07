import ComplementBand6449x807
import ComplementBand6449x1831
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6449to20590 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6457≤q) (hi : q<20593) : ExcludesPrime (6449*q) := by
  by_cases l6457 : q<14649
  · exact exclusion6449x807 prime mod (by omega) l6457
  exact exclusion6449x1831 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

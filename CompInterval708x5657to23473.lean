import ComplementBand5657x708
import ComplementBand5657x1732
import ComplementBand5657x2756
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5657to23473 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5665≤q) (hi : q<23481) : ExcludesPrime (5657*q) := by
  by_cases l5665 : q<13857
  · exact exclusion5657x708 prime mod (by omega) l5665
  by_cases l13857 : q<22049
  · exact exclusion5657x1732 prime mod (by omega) l13857
  exact exclusion5657x2756 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

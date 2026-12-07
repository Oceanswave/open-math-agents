import ComplementBand4817x603
import ComplementBand4817x1627
import ComplementBand4817x2651
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4817to27566 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4825≤q) (hi : q<27569) : ExcludesPrime (4817*q) := by
  by_cases l4825 : q<13017
  · exact exclusion4817x603 prime mod (by omega) l4825
  by_cases l13017 : q<21209
  · exact exclusion4817x1627 prime mod (by omega) l13017
  exact exclusion4817x2651 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

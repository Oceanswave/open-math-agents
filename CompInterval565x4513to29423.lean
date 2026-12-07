import ComplementBand4513x565
import ComplementBand4513x1589
import ComplementBand4513x2613
import ComplementBand4513x3637
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4513to29423 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4521≤q) (hi : q<29425) : ExcludesPrime (4513*q) := by
  by_cases l4521 : q<12713
  · exact exclusion4513x565 prime mod (by omega) l4521
  by_cases l12713 : q<20905
  · exact exclusion4513x1589 prime mod (by omega) l12713
  by_cases l20905 : q<29097
  · exact exclusion4513x2613 prime mod (by omega) l20905
  exact exclusion4513x3637 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

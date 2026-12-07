import ComplementBand4273x535
import ComplementBand4273x1559
import ComplementBand4273x2583
import ComplementBand4273x3607
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4273to31075 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4281≤q) (hi : q<31081) : ExcludesPrime (4273*q) := by
  by_cases l4281 : q<12473
  · exact exclusion4273x535 prime mod (by omega) l4281
  by_cases l12473 : q<20665
  · exact exclusion4273x1559 prime mod (by omega) l12473
  by_cases l20665 : q<28857
  · exact exclusion4273x2583 prime mod (by omega) l20665
  exact exclusion4273x3607 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

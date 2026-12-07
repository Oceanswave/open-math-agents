import ComplementBand4793x600
import ComplementBand4793x1624
import ComplementBand4793x2648
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4793to27704 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4801≤q) (hi : q<27705) : ExcludesPrime (4793*q) := by
  by_cases l4801 : q<12993
  · exact exclusion4793x600 prime mod (by omega) l4801
  by_cases l12993 : q<21185
  · exact exclusion4793x1624 prime mod (by omega) l12993
  exact exclusion4793x2648 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

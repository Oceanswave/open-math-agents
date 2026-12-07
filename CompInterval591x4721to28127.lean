import ComplementBand4721x591
import ComplementBand4721x1615
import ComplementBand4721x2639
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4721to28127 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4729≤q) (hi : q<28129) : ExcludesPrime (4721*q) := by
  by_cases l4729 : q<12921
  · exact exclusion4721x591 prime mod (by omega) l4729
  by_cases l12921 : q<21113
  · exact exclusion4721x1615 prime mod (by omega) l12921
  exact exclusion4721x2639 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

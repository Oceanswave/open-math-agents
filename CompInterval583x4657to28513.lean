import ComplementBand4657x583
import ComplementBand4657x1607
import ComplementBand4657x2631
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4657to28513 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4665≤q) (hi : q<28521) : ExcludesPrime (4657*q) := by
  by_cases l4665 : q<12857
  · exact exclusion4657x583 prime mod (by omega) l4665
  by_cases l12857 : q<21049
  · exact exclusion4657x1607 prime mod (by omega) l12857
  exact exclusion4657x2631 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

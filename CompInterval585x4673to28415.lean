import ComplementBand4673x585
import ComplementBand4673x1609
import ComplementBand4673x2633
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4673to28415 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4681≤q) (hi : q<28417) : ExcludesPrime (4673*q) := by
  by_cases l4681 : q<12873
  · exact exclusion4673x585 prime mod (by omega) l4681
  by_cases l12873 : q<21065
  · exact exclusion4673x1609 prime mod (by omega) l12873
  exact exclusion4673x2633 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

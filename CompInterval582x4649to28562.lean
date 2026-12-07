import ComplementBand4649x582
import ComplementBand4649x1606
import ComplementBand4649x2630
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4649to28562 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4657≤q) (hi : q<28569) : ExcludesPrime (4649*q) := by
  by_cases l4657 : q<12849
  · exact exclusion4649x582 prime mod (by omega) l4657
  by_cases l12849 : q<21041
  · exact exclusion4649x1606 prime mod (by omega) l12849
  exact exclusion4649x2630 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

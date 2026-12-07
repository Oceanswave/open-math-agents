import ComplementBand4457x558
import ComplementBand4457x1582
import ComplementBand4457x2606
import ComplementBand4457x3630
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4457to29793 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4465≤q) (hi : q<29801) : ExcludesPrime (4457*q) := by
  by_cases l4465 : q<12657
  · exact exclusion4457x558 prime mod (by omega) l4465
  by_cases l12657 : q<20849
  · exact exclusion4457x1582 prime mod (by omega) l12657
  by_cases l20849 : q<29041
  · exact exclusion4457x2606 prime mod (by omega) l20849
  exact exclusion4457x3630 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

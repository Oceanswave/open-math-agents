import ComplementBand6553x820
import ComplementBand6553x1844
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6553to20263 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6561≤q) (hi : q<20265) : ExcludesPrime (6553*q) := by
  by_cases l6561 : q<14753
  · exact exclusion6553x820 prime mod (by omega) l6561
  exact exclusion6553x1844 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

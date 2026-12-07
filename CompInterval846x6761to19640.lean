import ComplementBand6761x846
import ComplementBand6761x1870
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6761to19640 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6769≤q) (hi : q<19641) : ExcludesPrime (6761*q) := by
  by_cases l6769 : q<14961
  · exact exclusion6761x846 prime mod (by omega) l6769
  exact exclusion6761x1870 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

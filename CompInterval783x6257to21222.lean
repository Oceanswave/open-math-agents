import ComplementBand6257x783
import ComplementBand6257x1807
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6257to21222 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6265≤q) (hi : q<21225) : ExcludesPrime (6257*q) := by
  by_cases l6265 : q<14457
  · exact exclusion6257x783 prime mod (by omega) l6265
  exact exclusion6257x1807 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

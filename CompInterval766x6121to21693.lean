import ComplementBand6121x766
import ComplementBand6121x1790
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6121to21693 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6129≤q) (hi : q<21697) : ExcludesPrime (6121*q) := by
  by_cases l6129 : q<14321
  · exact exclusion6121x766 prime mod (by omega) l6129
  exact exclusion6121x1790 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

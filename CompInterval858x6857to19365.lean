import ComplementBand6857x858
import ComplementBand6857x1882
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6857to19365 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6865≤q) (hi : q<19369) : ExcludesPrime (6857*q) := by
  by_cases l6865 : q<15057
  · exact exclusion6857x858 prime mod (by omega) l6865
  exact exclusion6857x1882 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

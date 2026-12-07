import ComplementBand6961x871
import ComplementBand6961x1895
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6961to19075 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6969≤q) (hi : q<19081) : ExcludesPrime (6961*q) := by
  by_cases l6969 : q<15161
  · exact exclusion6961x871 prime mod (by omega) l6969
  exact exclusion6961x1895 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

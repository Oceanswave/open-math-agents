import ComplementBand6113x765
import ComplementBand6113x1789
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6113to21722 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6121≤q) (hi : q<21729) : ExcludesPrime (6113*q) := by
  by_cases l6121 : q<14313
  · exact exclusion6113x765 prime mod (by omega) l6121
  exact exclusion6113x1789 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

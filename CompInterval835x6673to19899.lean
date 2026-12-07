import ComplementBand6673x835
import ComplementBand6673x1859
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6673to19899 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6681≤q) (hi : q<19905) : ExcludesPrime (6673*q) := by
  by_cases l6681 : q<14873
  · exact exclusion6673x835 prime mod (by omega) l6681
  exact exclusion6673x1859 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

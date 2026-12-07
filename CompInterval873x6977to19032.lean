import ComplementBand6977x873
import ComplementBand6977x1897
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6977to19032 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6985≤q) (hi : q<19033) : ExcludesPrime (6977*q) := by
  by_cases l6985 : q<15177
  · exact exclusion6977x873 prime mod (by omega) l6985
  exact exclusion6977x1897 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

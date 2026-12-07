import ComplementBand7297x913
import ComplementBand7297x1937
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7297to18197 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7305≤q) (hi : q<18201) : ExcludesPrime (7297*q) := by
  by_cases l7305 : q<15497
  · exact exclusion7297x913 prime mod (by omega) l7305
  exact exclusion7297x1937 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

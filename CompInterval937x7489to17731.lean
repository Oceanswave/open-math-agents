import ComplementBand7489x937
import ComplementBand7489x1961
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7489to17731 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7497≤q) (hi : q<17737) : ExcludesPrime (7489*q) := by
  by_cases l7497 : q<15689
  · exact exclusion7489x937 prime mod (by omega) l7497
  exact exclusion7489x1961 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

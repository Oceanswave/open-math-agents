import ComplementBand7321x916
import ComplementBand7321x1940
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7321to18137 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7329≤q) (hi : q<18145) : ExcludesPrime (7321*q) := by
  by_cases l7329 : q<15521
  · exact exclusion7321x916 prime mod (by omega) l7329
  exact exclusion7321x1940 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

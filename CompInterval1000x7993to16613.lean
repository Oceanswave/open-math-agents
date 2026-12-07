import ComplementBand7993x1000
import ComplementBand7993x2024
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7993to16613 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8001≤q) (hi : q<16617) : ExcludesPrime (7993*q) := by
  by_cases l8001 : q<16193
  · exact exclusion7993x1000 prime mod (by omega) l8001
  exact exclusion7993x2024 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

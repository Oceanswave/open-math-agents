import ComplementBand17x11180
import ComplementBand17x12204
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to100000 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 89441≤q) (hi : q<100001) : ExcludesPrime (17*q) := by
  by_cases l89441 : q<97633
  · exact exclusion17x11180 prime mod (by omega) l89441
  exact exclusion17x12204 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand6521x816
import ComplementBand6521x1840
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6521to20363 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6529≤q) (hi : q<20369) : ExcludesPrime (6521*q) := by
  by_cases l6529 : q<14721
  · exact exclusion6521x816 prime mod (by omega) l6529
  exact exclusion6521x1840 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

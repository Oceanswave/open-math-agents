import ComplementBand6569x822
import ComplementBand6569x1846
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6569to20214 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6577≤q) (hi : q<20217) : ExcludesPrime (6569*q) := by
  by_cases l6577 : q<14769
  · exact exclusion6569x822 prime mod (by omega) l6577
  exact exclusion6569x1846 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

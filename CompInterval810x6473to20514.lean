import ComplementBand6473x810
import ComplementBand6473x1834
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6473to20514 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6481≤q) (hi : q<20521) : ExcludesPrime (6473*q) := by
  by_cases l6481 : q<14673
  · exact exclusion6473x810 prime mod (by omega) l6481
  exact exclusion6473x1834 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

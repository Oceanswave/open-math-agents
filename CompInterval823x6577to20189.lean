import ComplementBand6577x823
import ComplementBand6577x1847
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6577to20189 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6585≤q) (hi : q<20193) : ExcludesPrime (6577*q) := by
  by_cases l6585 : q<14777
  · exact exclusion6577x823 prime mod (by omega) l6585
  exact exclusion6577x1847 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

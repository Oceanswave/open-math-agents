import ComplementBand6361x796
import ComplementBand6361x1820
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6361to20875 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6369≤q) (hi : q<20881) : ExcludesPrime (6361*q) := by
  by_cases l6369 : q<14561
  · exact exclusion6361x796 prime mod (by omega) l6369
  exact exclusion6361x1820 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

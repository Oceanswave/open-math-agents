import ComplementBand6353x795
import ComplementBand6353x1819
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6353to20901 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6361≤q) (hi : q<20905) : ExcludesPrime (6353*q) := by
  by_cases l6361 : q<14553
  · exact exclusion6353x795 prime mod (by omega) l6361
  exact exclusion6353x1819 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

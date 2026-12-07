import ComplementBand6793x850
import ComplementBand6793x1874
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6793to19547 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6801≤q) (hi : q<19553) : ExcludesPrime (6793*q) := by
  by_cases l6801 : q<14993
  · exact exclusion6793x850 prime mod (by omega) l6801
  exact exclusion6793x1874 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand6529x817
import ComplementBand6529x1841
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6529to20338 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6537≤q) (hi : q<20345) : ExcludesPrime (6529*q) := by
  by_cases l6537 : q<14729
  · exact exclusion6529x817 prime mod (by omega) l6537
  exact exclusion6529x1841 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand6841x856
import ComplementBand6841x1880
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6841to19410 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6849≤q) (hi : q<19417) : ExcludesPrime (6841*q) := by
  by_cases l6849 : q<15041
  · exact exclusion6841x856 prime mod (by omega) l6849
  exact exclusion6841x1880 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

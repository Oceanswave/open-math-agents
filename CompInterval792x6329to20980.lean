import ComplementBand6329x792
import ComplementBand6329x1816
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6329to20980 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6337≤q) (hi : q<20985) : ExcludesPrime (6329*q) := by
  by_cases l6337 : q<14529
  · exact exclusion6329x792 prime mod (by omega) l6337
  exact exclusion6329x1816 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand6833x855
import ComplementBand6833x1879
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6833to19433 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6841≤q) (hi : q<19441) : ExcludesPrime (6833*q) := by
  by_cases l6841 : q<15033
  · exact exclusion6833x855 prime mod (by omega) l6841
  exact exclusion6833x1879 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

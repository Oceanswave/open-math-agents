import ComplementBand7129x892
import ComplementBand7129x1916
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7129to18626 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7137≤q) (hi : q<18633) : ExcludesPrime (7129*q) := by
  by_cases l7137 : q<15329
  · exact exclusion7129x892 prime mod (by omega) l7137
  exact exclusion7129x1916 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

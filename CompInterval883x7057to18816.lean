import ComplementBand7057x883
import ComplementBand7057x1907
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7057to18816 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7065≤q) (hi : q<18817) : ExcludesPrime (7057*q) := by
  by_cases l7065 : q<15257
  · exact exclusion7057x883 prime mod (by omega) l7065
  exact exclusion7057x1907 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

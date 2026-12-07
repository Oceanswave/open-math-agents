import ComplementBand7841x981
import ComplementBand7841x2005
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7841to16935 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7849≤q) (hi : q<16937) : ExcludesPrime (7841*q) := by
  by_cases l7849 : q<16041
  · exact exclusion7841x981 prime mod (by omega) l7849
  exact exclusion7841x2005 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

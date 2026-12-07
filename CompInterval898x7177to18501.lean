import ComplementBand7177x898
import ComplementBand7177x1922
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7177to18501 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7185≤q) (hi : q<18505) : ExcludesPrime (7177*q) := by
  by_cases l7185 : q<15377
  · exact exclusion7177x898 prime mod (by omega) l7185
  exact exclusion7177x1922 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand7481x936
import ComplementBand7481x1960
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7481to17749 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7489≤q) (hi : q<17753) : ExcludesPrime (7481*q) := by
  by_cases l7489 : q<15681
  · exact exclusion7481x936 prime mod (by omega) l7489
  exact exclusion7481x1960 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

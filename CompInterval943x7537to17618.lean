import ComplementBand7537x943
import ComplementBand7537x1967
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7537to17618 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7545≤q) (hi : q<17625) : ExcludesPrime (7537*q) := by
  by_cases l7545 : q<15737
  · exact exclusion7537x943 prime mod (by omega) l7545
  exact exclusion7537x1967 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand5273x660
import ComplementBand5273x1684
import ComplementBand5273x2708
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5273to25182 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5281≤q) (hi : q<25185) : ExcludesPrime (5273*q) := by
  by_cases l5281 : q<13473
  · exact exclusion5273x660 prime mod (by omega) l5281
  by_cases l13473 : q<21665
  · exact exclusion5273x1684 prime mod (by omega) l13473
  exact exclusion5273x2708 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

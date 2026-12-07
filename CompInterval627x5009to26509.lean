import ComplementBand5009x627
import ComplementBand5009x1651
import ComplementBand5009x2675
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5009to26509 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5017≤q) (hi : q<26513) : ExcludesPrime (5009*q) := by
  by_cases l5017 : q<13209
  · exact exclusion5009x627 prime mod (by omega) l5017
  by_cases l13209 : q<21401
  · exact exclusion5009x1651 prime mod (by omega) l13209
  exact exclusion5009x2675 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

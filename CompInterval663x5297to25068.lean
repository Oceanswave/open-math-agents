import ComplementBand5297x663
import ComplementBand5297x1687
import ComplementBand5297x2711
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5297to25068 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5305≤q) (hi : q<25073) : ExcludesPrime (5297*q) := by
  by_cases l5305 : q<13497
  · exact exclusion5297x663 prime mod (by omega) l5305
  by_cases l13497 : q<21689
  · exact exclusion5297x1687 prime mod (by omega) l13497
  exact exclusion5297x2711 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

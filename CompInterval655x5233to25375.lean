import ComplementBand5233x655
import ComplementBand5233x1679
import ComplementBand5233x2703
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5233to25375 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5241≤q) (hi : q<25377) : ExcludesPrime (5233*q) := by
  by_cases l5241 : q<13433
  · exact exclusion5233x655 prime mod (by omega) l5241
  by_cases l13433 : q<21625
  · exact exclusion5233x1679 prime mod (by omega) l13433
  exact exclusion5233x2703 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

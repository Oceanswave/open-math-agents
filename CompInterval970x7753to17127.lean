import ComplementBand7753x970
import ComplementBand7753x1994
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7753to17127 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7761≤q) (hi : q<17129) : ExcludesPrime (7753*q) := by
  by_cases l7761 : q<15953
  · exact exclusion7753x970 prime mod (by omega) l7761
  exact exclusion7753x1994 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand8009x1002
import ComplementBand8009x2026
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8009to16579 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8017≤q) (hi : q<16585) : ExcludesPrime (8009*q) := by
  by_cases l8017 : q<16209
  · exact exclusion8009x1002 prime mod (by omega) l8017
  exact exclusion8009x2026 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

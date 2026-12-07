import ComplementBand8969x1122
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8969to14805 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8977≤q) (hi : q<14809) : ExcludesPrime (8969*q) := by
  exact exclusion8969x1122 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

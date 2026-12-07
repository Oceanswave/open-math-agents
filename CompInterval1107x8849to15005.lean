import ComplementBand8849x1107
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8849to15005 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8857≤q) (hi : q<15009) : ExcludesPrime (8849*q) := by
  exact exclusion8849x1107 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

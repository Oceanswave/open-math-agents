import ComplementBand8369x1047
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8369to15866 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8377≤q) (hi : q<15873) : ExcludesPrime (8369*q) := by
  exact exclusion8369x1047 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

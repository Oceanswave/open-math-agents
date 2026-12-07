import ComplementBand8537x1068
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8537to15554 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8545≤q) (hi : q<15561) : ExcludesPrime (8537*q) := by
  exact exclusion8537x1068 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

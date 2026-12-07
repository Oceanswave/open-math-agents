import ComplementBand8609x1077
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8609to15424 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8617≤q) (hi : q<15425) : ExcludesPrime (8609*q) := by
  exact exclusion8609x1077 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand8641x1081
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8641to15367 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8649≤q) (hi : q<15369) : ExcludesPrime (8641*q) := by
  exact exclusion8641x1081 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

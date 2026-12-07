import ComplementBand8513x1065
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8513to15598 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8521≤q) (hi : q<15601) : ExcludesPrime (8513*q) := by
  exact exclusion8513x1065 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand8329x1042
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8329to15942 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8337≤q) (hi : q<15945) : ExcludesPrime (8329*q) := by
  exact exclusion8329x1042 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

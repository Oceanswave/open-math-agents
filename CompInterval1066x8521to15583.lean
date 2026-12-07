import ComplementBand8521x1066
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8521to15583 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8529≤q) (hi : q<15585) : ExcludesPrime (8521*q) := by
  exact exclusion8521x1066 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand8761x1096
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8761to15156 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8769≤q) (hi : q<15161) : ExcludesPrime (8761*q) := by
  exact exclusion8761x1096 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

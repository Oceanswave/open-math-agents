import ComplementBand8737x1093
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8737to15198 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8745≤q) (hi : q<15201) : ExcludesPrime (8737*q) := by
  exact exclusion8737x1093 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

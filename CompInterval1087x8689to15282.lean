import ComplementBand8689x1087
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8689to15282 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8697≤q) (hi : q<15289) : ExcludesPrime (8689*q) := by
  exact exclusion8689x1087 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

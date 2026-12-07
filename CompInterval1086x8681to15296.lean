import ComplementBand8681x1086
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8681to15296 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8689≤q) (hi : q<15297) : ExcludesPrime (8681*q) := by
  exact exclusion8681x1086 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

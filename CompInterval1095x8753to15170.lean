import ComplementBand8753x1095
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8753to15170 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8761≤q) (hi : q<15177) : ExcludesPrime (8753*q) := by
  exact exclusion8753x1095 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

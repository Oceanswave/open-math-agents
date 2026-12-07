import ComplementBand8297x1038
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8297to16004 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8305≤q) (hi : q<16009) : ExcludesPrime (8297*q) := by
  exact exclusion8297x1038 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

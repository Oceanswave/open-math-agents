import ComplementBand8161x1021
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8161to16271 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8169≤q) (hi : q<16273) : ExcludesPrime (8161*q) := by
  exact exclusion8161x1021 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

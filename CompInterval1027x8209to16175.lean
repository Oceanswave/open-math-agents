import ComplementBand8209x1027
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8209to16175 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8217≤q) (hi : q<16177) : ExcludesPrime (8209*q) := by
  exact exclusion8209x1027 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

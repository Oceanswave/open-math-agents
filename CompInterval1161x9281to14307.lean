import ComplementBand9281x1161
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9281to14307 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9289≤q) (hi : q<14313) : ExcludesPrime (9281*q) := by
  exact exclusion9281x1161 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

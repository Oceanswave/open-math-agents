import ComplementBand9697x1213
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9697to13693 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9705≤q) (hi : q<13697) : ExcludesPrime (9697*q) := by
  exact exclusion9697x1213 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

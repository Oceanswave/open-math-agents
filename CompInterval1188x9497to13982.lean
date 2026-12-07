import ComplementBand9497x1188
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9497to13982 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9505≤q) (hi : q<13985) : ExcludesPrime (9497*q) := by
  exact exclusion9497x1188 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand9601x1201
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9601to13830 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9609≤q) (hi : q<13833) : ExcludesPrime (9601*q) := by
  exact exclusion9601x1201 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand9817x1228
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9817to13526 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9825≤q) (hi : q<13529) : ExcludesPrime (9817*q) := by
  exact exclusion9817x1228 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

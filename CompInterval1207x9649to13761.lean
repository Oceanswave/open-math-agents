import ComplementBand9649x1207
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9649to13761 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9657≤q) (hi : q<13769) : ExcludesPrime (9649*q) := by
  exact exclusion9649x1207 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

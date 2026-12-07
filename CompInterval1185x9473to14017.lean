import ComplementBand9473x1185
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9473to14017 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9481≤q) (hi : q<14025) : ExcludesPrime (9473*q) := by
  exact exclusion9473x1185 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

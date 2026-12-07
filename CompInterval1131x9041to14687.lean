import ComplementBand9041x1131
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9041to14687 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9049≤q) (hi : q<14689) : ExcludesPrime (9041*q) := by
  exact exclusion9041x1131 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

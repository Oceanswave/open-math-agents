import ComplementBand9049x1132
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9049to14674 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9057≤q) (hi : q<14681) : ExcludesPrime (9049*q) := by
  exact exclusion9049x1132 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

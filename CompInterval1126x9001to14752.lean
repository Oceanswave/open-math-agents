import ComplementBand9001x1126
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9001to14752 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9009≤q) (hi : q<14753) : ExcludesPrime (9001*q) := by
  exact exclusion9001x1126 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

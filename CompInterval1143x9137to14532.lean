import ComplementBand9137x1143
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9137to14532 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9145≤q) (hi : q<14537) : ExcludesPrime (9137*q) := by
  exact exclusion9137x1143 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

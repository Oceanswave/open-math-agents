import ComplementBand9257x1158
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9257to14344 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9265≤q) (hi : q<14345) : ExcludesPrime (9257*q) := by
  exact exclusion9257x1158 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

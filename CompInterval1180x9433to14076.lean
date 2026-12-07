import ComplementBand9433x1180
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9433to14076 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9441≤q) (hi : q<14081) : ExcludesPrime (9433*q) := by
  exact exclusion9433x1180 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

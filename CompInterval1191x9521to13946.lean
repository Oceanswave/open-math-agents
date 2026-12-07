import ComplementBand9521x1191
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9521to13946 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9529≤q) (hi : q<13953) : ExcludesPrime (9521*q) := by
  exact exclusion9521x1191 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

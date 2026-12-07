import ComplementBand9241x1156
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9241to14369 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9249≤q) (hi : q<14377) : ExcludesPrime (9241*q) := by
  exact exclusion9241x1156 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

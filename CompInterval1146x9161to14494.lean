import ComplementBand9161x1146
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9161to14494 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9169≤q) (hi : q<14497) : ExcludesPrime (9161*q) := by
  exact exclusion9161x1146 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

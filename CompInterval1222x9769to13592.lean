import ComplementBand9769x1222
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9769to13592 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9777≤q) (hi : q<13593) : ExcludesPrime (9769*q) := by
  exact exclusion9769x1222 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

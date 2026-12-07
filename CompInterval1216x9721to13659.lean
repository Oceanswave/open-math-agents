import ComplementBand9721x1216
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9721to13659 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9729≤q) (hi : q<13665) : ExcludesPrime (9721*q) := by
  exact exclusion9721x1216 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

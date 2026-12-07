import ComplementBand9833x1230
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9833to13504 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9841≤q) (hi : q<13505) : ExcludesPrime (9833*q) := by
  exact exclusion9833x1230 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

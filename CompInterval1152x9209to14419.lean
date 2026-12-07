import ComplementBand9209x1152
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9209to14419 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9217≤q) (hi : q<14425) : ExcludesPrime (9209*q) := by
  exact exclusion9209x1152 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

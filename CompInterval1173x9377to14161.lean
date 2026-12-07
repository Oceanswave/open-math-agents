import ComplementBand9377x1173
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9377to14161 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9385≤q) (hi : q<14169) : ExcludesPrime (9377*q) := by
  exact exclusion9377x1173 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

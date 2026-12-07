import ComplementBand9337x1168
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9337to14221 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9345≤q) (hi : q<14225) : ExcludesPrime (9337*q) := by
  exact exclusion9337x1168 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

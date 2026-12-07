import ComplementBand9929x1242
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9929to13373 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9937≤q) (hi : q<13377) : ExcludesPrime (9929*q) := by
  exact exclusion9929x1242 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

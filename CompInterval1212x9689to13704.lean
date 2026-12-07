import ComplementBand9689x1212
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9689to13704 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9697≤q) (hi : q<13705) : ExcludesPrime (9689*q) := by
  exact exclusion9689x1212 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

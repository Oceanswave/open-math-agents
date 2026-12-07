import ComplementBand8377x1048
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8377to15851 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8385≤q) (hi : q<15857) : ExcludesPrime (8377*q) := by
  exact exclusion8377x1048 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

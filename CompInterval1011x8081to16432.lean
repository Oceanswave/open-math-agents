import ComplementBand8081x1011
import ComplementBand8081x2035
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8081to16432 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8089≤q) (hi : q<16433) : ExcludesPrime (8081*q) := by
  by_cases l8089 : q<16281
  · exact exclusion8081x1011 prime mod (by omega) l8089
  exact exclusion8081x2035 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand8017x1003
import ComplementBand8017x2027
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8017to16563 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8025≤q) (hi : q<16569) : ExcludesPrime (8017*q) := by
  by_cases l8025 : q<16217
  · exact exclusion8017x1003 prime mod (by omega) l8025
  exact exclusion8017x2027 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

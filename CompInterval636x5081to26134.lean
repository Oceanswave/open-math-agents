import ComplementBand5081x636
import ComplementBand5081x1660
import ComplementBand5081x2684
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5081to26134 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5089≤q) (hi : q<26137) : ExcludesPrime (5081*q) := by
  by_cases l5089 : q<13281
  · exact exclusion5081x636 prime mod (by omega) l5089
  by_cases l13281 : q<21473
  · exact exclusion5081x1660 prime mod (by omega) l13281
  exact exclusion5081x2684 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

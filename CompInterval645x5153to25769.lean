import ComplementBand5153x645
import ComplementBand5153x1669
import ComplementBand5153x2693
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5153to25769 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5161≤q) (hi : q<25777) : ExcludesPrime (5153*q) := by
  by_cases l5161 : q<13353
  · exact exclusion5153x645 prime mod (by omega) l5161
  by_cases l13353 : q<21545
  · exact exclusion5153x1669 prime mod (by omega) l13353
  exact exclusion5153x2693 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

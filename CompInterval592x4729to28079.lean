import ComplementBand4729x592
import ComplementBand4729x1616
import ComplementBand4729x2640
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4729to28079 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4737≤q) (hi : q<28081) : ExcludesPrime (4729*q) := by
  by_cases l4737 : q<12929
  · exact exclusion4729x592 prime mod (by omega) l4737
  by_cases l12929 : q<21121
  · exact exclusion4729x1616 prime mod (by omega) l12929
  exact exclusion4729x2640 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

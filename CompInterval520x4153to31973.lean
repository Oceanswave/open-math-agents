import ComplementBand4153x520
import ComplementBand4153x1544
import ComplementBand4153x2568
import ComplementBand4153x3592
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4153to31973 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4161≤q) (hi : q<31977) : ExcludesPrime (4153*q) := by
  by_cases l4161 : q<12353
  · exact exclusion4153x520 prime mod (by omega) l4161
  by_cases l12353 : q<20545
  · exact exclusion4153x1544 prime mod (by omega) l12353
  by_cases l20545 : q<28737
  · exact exclusion4153x2568 prime mod (by omega) l20545
  exact exclusion4153x3592 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand4409x552
import ComplementBand4409x1576
import ComplementBand4409x2600
import ComplementBand4409x3624
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4409to30117 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4417≤q) (hi : q<30121) : ExcludesPrime (4409*q) := by
  by_cases l4417 : q<12609
  · exact exclusion4409x552 prime mod (by omega) l4417
  by_cases l12609 : q<20801
  · exact exclusion4409x1576 prime mod (by omega) l12609
  by_cases l20801 : q<28993
  · exact exclusion4409x2600 prime mod (by omega) l20801
  exact exclusion4409x3624 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

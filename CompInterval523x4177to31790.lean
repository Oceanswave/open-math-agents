import ComplementBand4177x523
import ComplementBand4177x1547
import ComplementBand4177x2571
import ComplementBand4177x3595
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4177to31790 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4185≤q) (hi : q<31793) : ExcludesPrime (4177*q) := by
  by_cases l4185 : q<12377
  · exact exclusion4177x523 prime mod (by omega) l4185
  by_cases l12377 : q<20569
  · exact exclusion4177x1547 prime mod (by omega) l12377
  by_cases l20569 : q<28761
  · exact exclusion4177x2571 prime mod (by omega) l20569
  exact exclusion4177x3595 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand4441x556
import ComplementBand4441x1580
import ComplementBand4441x2604
import ComplementBand4441x3628
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4441to29900 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4449≤q) (hi : q<29905) : ExcludesPrime (4441*q) := by
  by_cases l4449 : q<12641
  · exact exclusion4441x556 prime mod (by omega) l4449
  by_cases l12641 : q<20833
  · exact exclusion4441x1580 prime mod (by omega) l12641
  by_cases l20833 : q<29025
  · exact exclusion4441x2604 prime mod (by omega) l20833
  exact exclusion4441x3628 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

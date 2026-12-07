import ComplementBand4201x526
import ComplementBand4201x1550
import ComplementBand4201x2574
import ComplementBand4201x3598
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4201to31608 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4209≤q) (hi : q<31609) : ExcludesPrime (4201*q) := by
  by_cases l4209 : q<12401
  · exact exclusion4201x526 prime mod (by omega) l4209
  by_cases l12401 : q<20593
  · exact exclusion4201x1550 prime mod (by omega) l12401
  by_cases l20593 : q<28785
  · exact exclusion4201x2574 prime mod (by omega) l20593
  exact exclusion4201x3598 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

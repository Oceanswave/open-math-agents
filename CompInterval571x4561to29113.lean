import ComplementBand4561x571
import ComplementBand4561x1595
import ComplementBand4561x2619
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4561to29113 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4569≤q) (hi : q<29121) : ExcludesPrime (4561*q) := by
  by_cases l4569 : q<12761
  · exact exclusion4561x571 prime mod (by omega) l4569
  by_cases l12761 : q<20953
  · exact exclusion4561x1595 prime mod (by omega) l12761
  exact exclusion4561x2619 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

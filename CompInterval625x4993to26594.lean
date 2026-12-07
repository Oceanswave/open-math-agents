import ComplementBand4993x625
import ComplementBand4993x1649
import ComplementBand4993x2673
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4993to26594 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5001≤q) (hi : q<26601) : ExcludesPrime (4993*q) := by
  by_cases l5001 : q<13193
  · exact exclusion4993x625 prime mod (by omega) l5001
  by_cases l13193 : q<21385
  · exact exclusion4993x1649 prime mod (by omega) l13193
  exact exclusion4993x2673 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

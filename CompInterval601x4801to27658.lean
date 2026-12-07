import ComplementBand4801x601
import ComplementBand4801x1625
import ComplementBand4801x2649
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4801to27658 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4809≤q) (hi : q<27665) : ExcludesPrime (4801*q) := by
  by_cases l4809 : q<13001
  · exact exclusion4801x601 prime mod (by omega) l4809
  by_cases l13001 : q<21193
  · exact exclusion4801x1625 prime mod (by omega) l13001
  exact exclusion4801x2649 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

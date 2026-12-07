import ComplementBand7817x978
import ComplementBand7817x2002
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7817to16987 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7825≤q) (hi : q<16993) : ExcludesPrime (7817*q) := by
  by_cases l7825 : q<16017
  · exact exclusion7817x978 prime mod (by omega) l7825
  exact exclusion7817x2002 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

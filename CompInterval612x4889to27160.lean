import ComplementBand4889x612
import ComplementBand4889x1636
import ComplementBand4889x2660
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4889to27160 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4897≤q) (hi : q<27161) : ExcludesPrime (4889*q) := by
  by_cases l4897 : q<13089
  · exact exclusion4889x612 prime mod (by omega) l4897
  by_cases l13089 : q<21281
  · exact exclusion4889x1636 prime mod (by omega) l13089
  exact exclusion4889x2660 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

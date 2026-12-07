import ComplementBand4969x622
import ComplementBand4969x1646
import ComplementBand4969x2670
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4969to26723 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4977≤q) (hi : q<26729) : ExcludesPrime (4969*q) := by
  by_cases l4977 : q<13169
  · exact exclusion4969x622 prime mod (by omega) l4977
  by_cases l13169 : q<21361
  · exact exclusion4969x1646 prime mod (by omega) l13169
  exact exclusion4969x2670 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

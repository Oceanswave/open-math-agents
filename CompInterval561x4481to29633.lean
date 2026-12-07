import ComplementBand4481x561
import ComplementBand4481x1585
import ComplementBand4481x2609
import ComplementBand4481x3633
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4481to29633 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4489≤q) (hi : q<29641) : ExcludesPrime (4481*q) := by
  by_cases l4489 : q<12681
  · exact exclusion4481x561 prime mod (by omega) l4489
  by_cases l12681 : q<20873
  · exact exclusion4481x1585 prime mod (by omega) l12681
  by_cases l20873 : q<29065
  · exact exclusion4481x2609 prime mod (by omega) l20873
  exact exclusion4481x3633 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

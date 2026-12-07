import ComplementBand4241x531
import ComplementBand4241x1555
import ComplementBand4241x2579
import ComplementBand4241x3603
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4241to31310 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4249≤q) (hi : q<31313) : ExcludesPrime (4241*q) := by
  by_cases l4249 : q<12441
  · exact exclusion4241x531 prime mod (by omega) l4249
  by_cases l12441 : q<20633
  · exact exclusion4241x1555 prime mod (by omega) l12441
  by_cases l20633 : q<28825
  · exact exclusion4241x2579 prime mod (by omega) l20633
  exact exclusion4241x3603 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

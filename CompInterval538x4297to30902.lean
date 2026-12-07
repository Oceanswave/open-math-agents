import ComplementBand4297x538
import ComplementBand4297x1562
import ComplementBand4297x2586
import ComplementBand4297x3610
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4297to30902 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4305≤q) (hi : q<30905) : ExcludesPrime (4297*q) := by
  by_cases l4305 : q<12497
  · exact exclusion4297x538 prime mod (by omega) l4305
  by_cases l12497 : q<20689
  · exact exclusion4297x1562 prime mod (by omega) l12497
  by_cases l20689 : q<28881
  · exact exclusion4297x2586 prime mod (by omega) l20689
  exact exclusion4297x3610 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

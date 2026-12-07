import ComplementBand4289x537
import ComplementBand4289x1561
import ComplementBand4289x2585
import ComplementBand4289x3609
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4289to30960 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4297≤q) (hi : q<30961) : ExcludesPrime (4289*q) := by
  by_cases l4297 : q<12489
  · exact exclusion4289x537 prime mod (by omega) l4297
  by_cases l12489 : q<20681
  · exact exclusion4289x1561 prime mod (by omega) l12489
  by_cases l20681 : q<28873
  · exact exclusion4289x2585 prime mod (by omega) l20681
  exact exclusion4289x3609 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand41x4636
import ComplementBand41x5660
import ComplementBand41x6684
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to60000 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 37089≤q) (hi : q<60001) : ExcludesPrime (41*q) := by
  by_cases l37089 : q<45281
  · exact exclusion41x4636 prime mod (by omega) l37089
  by_cases l45281 : q<53473
  · exact exclusion41x5660 prime mod (by omega) l45281
  exact exclusion41x6684 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand4129x517
import ComplementBand4129x1541
import ComplementBand4129x2565
import ComplementBand4129x3589
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4129to32159 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4137≤q) (hi : q<32161) : ExcludesPrime (4129*q) := by
  by_cases l4137 : q<12329
  · exact exclusion4129x517 prime mod (by omega) l4137
  by_cases l12329 : q<20521
  · exact exclusion4129x1541 prime mod (by omega) l12329
  by_cases l20521 : q<28713
  · exact exclusion4129x2565 prime mod (by omega) l20521
  exact exclusion4129x3589 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

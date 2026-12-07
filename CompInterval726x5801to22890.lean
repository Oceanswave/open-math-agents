import ComplementBand5801x726
import ComplementBand5801x1750
import ComplementBand5801x2774
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5801to22890 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5809≤q) (hi : q<22897) : ExcludesPrime (5801*q) := by
  by_cases l5809 : q<14001
  · exact exclusion5801x726 prime mod (by omega) l5809
  by_cases l14001 : q<22193
  · exact exclusion5801x1750 prime mod (by omega) l14001
  exact exclusion5801x2774 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

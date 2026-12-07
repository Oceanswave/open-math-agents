import ComplementBand5737x718
import ComplementBand5737x1742
import ComplementBand5737x2766
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5737to23145 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5745≤q) (hi : q<23153) : ExcludesPrime (5737*q) := by
  by_cases l5745 : q<13937
  · exact exclusion5737x718 prime mod (by omega) l5745
  by_cases l13937 : q<22129
  · exact exclusion5737x1742 prime mod (by omega) l13937
  exact exclusion5737x2766 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

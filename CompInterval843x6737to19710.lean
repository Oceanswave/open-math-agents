import ComplementBand6737x843
import ComplementBand6737x1867
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6737to19710 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6745≤q) (hi : q<19713) : ExcludesPrime (6737*q) := by
  by_cases l6745 : q<14937
  · exact exclusion6737x843 prime mod (by omega) l6745
  exact exclusion6737x1867 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

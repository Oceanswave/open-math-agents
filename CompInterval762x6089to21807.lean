import ComplementBand6089x762
import ComplementBand6089x1786
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6089to21807 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6097≤q) (hi : q<21809) : ExcludesPrime (6089*q) := by
  by_cases l6097 : q<14289
  · exact exclusion6089x762 prime mod (by omega) l6097
  exact exclusion6089x1786 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

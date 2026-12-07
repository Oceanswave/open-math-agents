import ComplementBand6689x837
import ComplementBand6689x1861
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6689to19851 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6697≤q) (hi : q<19857) : ExcludesPrime (6689*q) := by
  by_cases l6697 : q<14889
  · exact exclusion6689x837 prime mod (by omega) l6697
  exact exclusion6689x1861 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

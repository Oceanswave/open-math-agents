import ComplementBand6337x793
import ComplementBand6337x1817
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6337to20954 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6345≤q) (hi : q<20961) : ExcludesPrime (6337*q) := by
  by_cases l6345 : q<14537
  · exact exclusion6337x793 prime mod (by omega) l6345
  exact exclusion6337x1817 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import ComplementBand4337x543
import ComplementBand4337x1567
import ComplementBand4337x2591
import ComplementBand4337x3615
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4337to30617 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4345≤q) (hi : q<30625) : ExcludesPrime (4337*q) := by
  by_cases l4345 : q<12537
  · exact exclusion4337x543 prime mod (by omega) l4345
  by_cases l12537 : q<20729
  · exact exclusion4337x1567 prime mod (by omega) l12537
  by_cases l20729 : q<28921
  · exact exclusion4337x2591 prime mod (by omega) l20729
  exact exclusion4337x3615 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

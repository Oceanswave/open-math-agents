import FastQuartic4922939x65536
import FastQuartic4988475x65536
namespace PowerfulEuclid.PrimeFactorBound
theorem covers4922939to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 39383513≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<39907801
  · exact Direction.fastFrom4922939 pr md lo h
  · exact Direction.fastFrom4988475 pr md (by omega) hi
#print axioms covers4922939to5054011
end PowerfulEuclid.PrimeFactorBound

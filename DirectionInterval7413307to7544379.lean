import FastQuartic7413307x65536
import FastQuartic7478843x65536
namespace PowerfulEuclid.PrimeFactorBound
theorem covers7413307to7544379 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 59306457≤p) (hi : p<60355033) : Excludes 3274878739 p := by
  by_cases h : p<59830745
  · exact Direction.fastFrom7413307 pr md lo h
  · exact Direction.fastFrom7478843 pr md (by omega) hi
#print axioms covers7413307to7544379
end PowerfulEuclid.PrimeFactorBound

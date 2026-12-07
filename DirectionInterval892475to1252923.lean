import QuarticDirection892475x16384
import QuarticDirection908859x16384
import QuarticDirection925243x16384
import QuarticDirection941627x16384
import QuarticDirection958011x16384
import QuarticDirection974395x16384
import FastQuartic990779x65536
import FastQuartic1056315x65536
import FastQuartic1121851x65536
import FastQuartic1187387x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint892475to925243 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7139801≤p) (hi : p<7401945) : Excludes 3274878739 p := by
  by_cases h : p<7270873
  · exact Direction.from892475 pr md lo h
  · exact Direction.from908859 pr md (by omega) hi
private theorem joint941627to974395 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7533017≤p) (hi : p<7795161) : Excludes 3274878739 p := by
  by_cases h : p<7664089
  · exact Direction.from941627 pr md lo h
  · exact Direction.from958011 pr md (by omega) hi
private theorem joint925243to974395 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7401945≤p) (hi : p<7795161) : Excludes 3274878739 p := by
  by_cases h : p<7533017
  · exact Direction.from925243 pr md lo h
  · exact joint941627to974395 pr md (by omega) hi
private theorem joint892475to974395 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7139801≤p) (hi : p<7795161) : Excludes 3274878739 p := by
  by_cases h : p<7401945
  · exact joint892475to925243 pr md lo h
  · exact joint925243to974395 pr md (by omega) hi
private theorem joint974395to1056315 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7795161≤p) (hi : p<8450521) : Excludes 3274878739 p := by
  by_cases h : p<7926233
  · exact Direction.from974395 pr md lo h
  · exact Direction.fastFrom990779 pr md (by omega) hi
private theorem joint1121851to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 8974809≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<9499097
  · exact Direction.fastFrom1121851 pr md lo h
  · exact Direction.fastFrom1187387 pr md (by omega) hi
private theorem joint1056315to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 8450521≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<8974809
  · exact Direction.fastFrom1056315 pr md lo h
  · exact joint1121851to1252923 pr md (by omega) hi
private theorem joint974395to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7795161≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<8450521
  · exact joint974395to1056315 pr md lo h
  · exact joint1056315to1252923 pr md (by omega) hi
theorem covers892475to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7139801≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<7795161
  · exact joint892475to974395 pr md lo h
  · exact joint974395to1252923 pr md (by omega) hi
#print axioms covers892475to1252923
end PowerfulEuclid.PrimeFactorBound

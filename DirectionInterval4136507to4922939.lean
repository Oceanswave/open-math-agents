import FastQuartic4136507x65536
import FastQuartic4202043x65536
import FastQuartic4267579x65536
import FastQuartic4333115x65536
import FastQuartic4398651x65536
import FastQuartic4464187x65536
import FastQuartic4529723x65536
import FastQuartic4595259x65536
import FastQuartic4660795x65536
import FastQuartic4726331x65536
import FastQuartic4791867x65536
import FastQuartic4857403x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint4202043to4333115 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33616345≤p) (hi : p<34664921) : Excludes 3274878739 p := by
  by_cases h : p<34140633
  · exact Direction.fastFrom4202043 pr md lo h
  · exact Direction.fastFrom4267579 pr md (by omega) hi
private theorem joint4136507to4333115 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33092057≤p) (hi : p<34664921) : Excludes 3274878739 p := by
  by_cases h : p<33616345
  · exact Direction.fastFrom4136507 pr md lo h
  · exact joint4202043to4333115 pr md (by omega) hi
private theorem joint4398651to4529723 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 35189209≤p) (hi : p<36237785) : Excludes 3274878739 p := by
  by_cases h : p<35713497
  · exact Direction.fastFrom4398651 pr md lo h
  · exact Direction.fastFrom4464187 pr md (by omega) hi
private theorem joint4333115to4529723 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 34664921≤p) (hi : p<36237785) : Excludes 3274878739 p := by
  by_cases h : p<35189209
  · exact Direction.fastFrom4333115 pr md lo h
  · exact joint4398651to4529723 pr md (by omega) hi
private theorem joint4136507to4529723 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33092057≤p) (hi : p<36237785) : Excludes 3274878739 p := by
  by_cases h : p<34664921
  · exact joint4136507to4333115 pr md lo h
  · exact joint4333115to4529723 pr md (by omega) hi
private theorem joint4595259to4726331 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 36762073≤p) (hi : p<37810649) : Excludes 3274878739 p := by
  by_cases h : p<37286361
  · exact Direction.fastFrom4595259 pr md lo h
  · exact Direction.fastFrom4660795 pr md (by omega) hi
private theorem joint4529723to4726331 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 36237785≤p) (hi : p<37810649) : Excludes 3274878739 p := by
  by_cases h : p<36762073
  · exact Direction.fastFrom4529723 pr md lo h
  · exact joint4595259to4726331 pr md (by omega) hi
private theorem joint4791867to4922939 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 38334937≤p) (hi : p<39383513) : Excludes 3274878739 p := by
  by_cases h : p<38859225
  · exact Direction.fastFrom4791867 pr md lo h
  · exact Direction.fastFrom4857403 pr md (by omega) hi
private theorem joint4726331to4922939 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 37810649≤p) (hi : p<39383513) : Excludes 3274878739 p := by
  by_cases h : p<38334937
  · exact Direction.fastFrom4726331 pr md lo h
  · exact joint4791867to4922939 pr md (by omega) hi
private theorem joint4529723to4922939 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 36237785≤p) (hi : p<39383513) : Excludes 3274878739 p := by
  by_cases h : p<37810649
  · exact joint4529723to4726331 pr md lo h
  · exact joint4726331to4922939 pr md (by omega) hi
theorem covers4136507to4922939 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33092057≤p) (hi : p<39383513) : Excludes 3274878739 p := by
  by_cases h : p<36237785
  · exact joint4136507to4529723 pr md lo h
  · exact joint4529723to4922939 pr md (by omega) hi
#print axioms covers4136507to4922939
end PowerfulEuclid.PrimeFactorBound

import FastQuartic3350075x65536
import FastQuartic3415611x65536
import FastQuartic3481147x65536
import FastQuartic3546683x65536
import FastQuartic3612219x65536
import FastQuartic3677755x65536
import FastQuartic3743291x65536
import FastQuartic3808827x65536
import FastQuartic3874363x65536
import FastQuartic3939899x65536
import FastQuartic4005435x65536
import FastQuartic4070971x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint3415611to3546683 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 27324889≤p) (hi : p<28373465) : Excludes 3274878739 p := by
  by_cases h : p<27849177
  · exact Direction.fastFrom3415611 pr md lo h
  · exact Direction.fastFrom3481147 pr md (by omega) hi
private theorem joint3350075to3546683 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<28373465) : Excludes 3274878739 p := by
  by_cases h : p<27324889
  · exact Direction.fastFrom3350075 pr md lo h
  · exact joint3415611to3546683 pr md (by omega) hi
private theorem joint3612219to3743291 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 28897753≤p) (hi : p<29946329) : Excludes 3274878739 p := by
  by_cases h : p<29422041
  · exact Direction.fastFrom3612219 pr md lo h
  · exact Direction.fastFrom3677755 pr md (by omega) hi
private theorem joint3546683to3743291 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 28373465≤p) (hi : p<29946329) : Excludes 3274878739 p := by
  by_cases h : p<28897753
  · exact Direction.fastFrom3546683 pr md lo h
  · exact joint3612219to3743291 pr md (by omega) hi
private theorem joint3350075to3743291 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<29946329) : Excludes 3274878739 p := by
  by_cases h : p<28373465
  · exact joint3350075to3546683 pr md lo h
  · exact joint3546683to3743291 pr md (by omega) hi
private theorem joint3808827to3939899 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 30470617≤p) (hi : p<31519193) : Excludes 3274878739 p := by
  by_cases h : p<30994905
  · exact Direction.fastFrom3808827 pr md lo h
  · exact Direction.fastFrom3874363 pr md (by omega) hi
private theorem joint3743291to3939899 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 29946329≤p) (hi : p<31519193) : Excludes 3274878739 p := by
  by_cases h : p<30470617
  · exact Direction.fastFrom3743291 pr md lo h
  · exact joint3808827to3939899 pr md (by omega) hi
private theorem joint4005435to4136507 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 32043481≤p) (hi : p<33092057) : Excludes 3274878739 p := by
  by_cases h : p<32567769
  · exact Direction.fastFrom4005435 pr md lo h
  · exact Direction.fastFrom4070971 pr md (by omega) hi
private theorem joint3939899to4136507 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 31519193≤p) (hi : p<33092057) : Excludes 3274878739 p := by
  by_cases h : p<32043481
  · exact Direction.fastFrom3939899 pr md lo h
  · exact joint4005435to4136507 pr md (by omega) hi
private theorem joint3743291to4136507 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 29946329≤p) (hi : p<33092057) : Excludes 3274878739 p := by
  by_cases h : p<31519193
  · exact joint3743291to3939899 pr md lo h
  · exact joint3939899to4136507 pr md (by omega) hi
theorem covers3350075to4136507 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<33092057) : Excludes 3274878739 p := by
  by_cases h : p<29946329
  · exact joint3350075to3743291 pr md lo h
  · exact joint3743291to4136507 pr md (by omega) hi
#print axioms covers3350075to4136507
end PowerfulEuclid.PrimeFactorBound

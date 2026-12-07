import FastQuartic2563643x65536
import FastQuartic2629179x65536
import FastQuartic2694715x65536
import FastQuartic2760251x65536
import FastQuartic2825787x65536
import FastQuartic2891323x65536
import FastQuartic2956859x65536
import FastQuartic3022395x65536
import FastQuartic3087931x65536
import FastQuartic3153467x65536
import FastQuartic3219003x65536
import FastQuartic3284539x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint2629179to2760251 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 21033433≤p) (hi : p<22082009) : Excludes 3274878739 p := by
  by_cases h : p<21557721
  · exact Direction.fastFrom2629179 pr md lo h
  · exact Direction.fastFrom2694715 pr md (by omega) hi
private theorem joint2563643to2760251 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 20509145≤p) (hi : p<22082009) : Excludes 3274878739 p := by
  by_cases h : p<21033433
  · exact Direction.fastFrom2563643 pr md lo h
  · exact joint2629179to2760251 pr md (by omega) hi
private theorem joint2825787to2956859 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 22606297≤p) (hi : p<23654873) : Excludes 3274878739 p := by
  by_cases h : p<23130585
  · exact Direction.fastFrom2825787 pr md lo h
  · exact Direction.fastFrom2891323 pr md (by omega) hi
private theorem joint2760251to2956859 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 22082009≤p) (hi : p<23654873) : Excludes 3274878739 p := by
  by_cases h : p<22606297
  · exact Direction.fastFrom2760251 pr md lo h
  · exact joint2825787to2956859 pr md (by omega) hi
private theorem joint2563643to2956859 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 20509145≤p) (hi : p<23654873) : Excludes 3274878739 p := by
  by_cases h : p<22082009
  · exact joint2563643to2760251 pr md lo h
  · exact joint2760251to2956859 pr md (by omega) hi
private theorem joint3022395to3153467 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 24179161≤p) (hi : p<25227737) : Excludes 3274878739 p := by
  by_cases h : p<24703449
  · exact Direction.fastFrom3022395 pr md lo h
  · exact Direction.fastFrom3087931 pr md (by omega) hi
private theorem joint2956859to3153467 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 23654873≤p) (hi : p<25227737) : Excludes 3274878739 p := by
  by_cases h : p<24179161
  · exact Direction.fastFrom2956859 pr md lo h
  · exact joint3022395to3153467 pr md (by omega) hi
private theorem joint3219003to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 25752025≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<26276313
  · exact Direction.fastFrom3219003 pr md lo h
  · exact Direction.fastFrom3284539 pr md (by omega) hi
private theorem joint3153467to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 25227737≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<25752025
  · exact Direction.fastFrom3153467 pr md lo h
  · exact joint3219003to3350075 pr md (by omega) hi
private theorem joint2956859to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 23654873≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<25227737
  · exact joint2956859to3153467 pr md lo h
  · exact joint3153467to3350075 pr md (by omega) hi
theorem covers2563643to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 20509145≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<23654873
  · exact joint2563643to2956859 pr md lo h
  · exact joint2956859to3350075 pr md (by omega) hi
#print axioms covers2563643to3350075
end PowerfulEuclid.PrimeFactorBound

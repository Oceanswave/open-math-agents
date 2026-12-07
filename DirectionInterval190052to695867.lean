import PrimeBand190052to194180
import PrimeBand194180to259716
import PrimeBand259716to325252
import PrimeBand325252to390788
import PrimeBand390788to456324
import PrimeBand456324to521860
import PrimeBand521860to587396
import PrimeBand587396to642619
import QuarticDirection642619x4096
import QuarticDirection646715x16384
import QuarticDirection663099x16384
import QuarticDirection679483x16384
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint190052to194180 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<1553441) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range1520417to1553441 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint194180to259716 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1553441≤p) (hi : p<2077729) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range1553441to2077729 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint259716to325252 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 2077729≤p) (hi : p<2602017) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range2077729to2602017 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint194180to325252 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1553441≤p) (hi : p<2602017) : Excludes 3274878739 p := by
  by_cases h : p<2077729
  · exact joint194180to259716 pr md lo h
  · exact joint259716to325252 pr md (by omega) hi
private theorem joint190052to325252 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<2602017) : Excludes 3274878739 p := by
  by_cases h : p<1553441
  · exact joint190052to194180 pr md lo h
  · exact joint194180to325252 pr md (by omega) hi
private theorem joint325252to390788 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 2602017≤p) (hi : p<3126305) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range2602017to3126305 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint390788to456324 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 3126305≤p) (hi : p<3650593) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range3126305to3650593 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint456324to521860 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 3650593≤p) (hi : p<4174881) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range3650593to4174881 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint390788to521860 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 3126305≤p) (hi : p<4174881) : Excludes 3274878739 p := by
  by_cases h : p<3650593
  · exact joint390788to456324 pr md lo h
  · exact joint456324to521860 pr md (by omega) hi
private theorem joint325252to521860 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 2602017≤p) (hi : p<4174881) : Excludes 3274878739 p := by
  by_cases h : p<3126305
  · exact joint325252to390788 pr md lo h
  · exact joint390788to521860 pr md (by omega) hi
private theorem joint190052to521860 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<4174881) : Excludes 3274878739 p := by
  by_cases h : p<2602017
  · exact joint190052to325252 pr md lo h
  · exact joint325252to521860 pr md (by omega) hi
private theorem joint521860to587396 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 4174881≤p) (hi : p<4699169) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range4174881to4699169 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint587396to642619 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 4699169≤p) (hi : p<5140953) : Excludes 3274878739 p := by
  intro b k x y cap div xp xy yp cop eq sm
  exact range4699169to5140953 pr md lo hi b k x y (by omega) div xp xy yp cop eq sm
private theorem joint587396to646715 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 4699169≤p) (hi : p<5173721) : Excludes 3274878739 p := by
  by_cases h : p<5140953
  · exact joint587396to642619 pr md lo h
  · exact Direction.from642619 pr md (by omega) hi
private theorem joint521860to646715 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 4174881≤p) (hi : p<5173721) : Excludes 3274878739 p := by
  by_cases h : p<4699169
  · exact joint521860to587396 pr md lo h
  · exact joint587396to646715 pr md (by omega) hi
private theorem joint663099to695867 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5304793≤p) (hi : p<5566937) : Excludes 3274878739 p := by
  by_cases h : p<5435865
  · exact Direction.from663099 pr md lo h
  · exact Direction.from679483 pr md (by omega) hi
private theorem joint646715to695867 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5173721≤p) (hi : p<5566937) : Excludes 3274878739 p := by
  by_cases h : p<5304793
  · exact Direction.from646715 pr md lo h
  · exact joint663099to695867 pr md (by omega) hi
private theorem joint521860to695867 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 4174881≤p) (hi : p<5566937) : Excludes 3274878739 p := by
  by_cases h : p<5173721
  · exact joint521860to646715 pr md lo h
  · exact joint646715to695867 pr md (by omega) hi
theorem covers190052to695867 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<5566937) : Excludes 3274878739 p := by
  by_cases h : p<4174881
  · exact joint190052to521860 pr md lo h
  · exact joint521860to695867 pr md (by omega) hi
#print axioms covers190052to695867
end PowerfulEuclid.PrimeFactorBound

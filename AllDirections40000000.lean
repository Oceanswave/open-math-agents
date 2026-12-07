import DirectionInterval190052to695867
import DirectionInterval695867to892475
import DirectionInterval892475to1252923
import DirectionInterval1252923to2039355
import DirectionInterval2039355to2563643
import DirectionInterval2563643to3350075
import DirectionInterval3350075to4136507
import DirectionInterval4136507to4922939
import DirectionInterval4922939to5054011
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint190052to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<5566937
  · exact covers190052to695867 pr md lo h
  · exact covers695867to892475 pr md (by omega) hi
private theorem joint892475to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7139801≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<10023385
  · exact covers892475to1252923 pr md lo h
  · exact covers1252923to2039355 pr md (by omega) hi
private theorem joint190052to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<7139801
  · exact joint190052to892475 pr md lo h
  · exact joint892475to2039355 pr md (by omega) hi
private theorem joint2039355to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<20509145
  · exact covers2039355to2563643 pr md lo h
  · exact covers2563643to3350075 pr md (by omega) hi
private theorem joint4136507to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33092057≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<39383513
  · exact covers4136507to4922939 pr md lo h
  · exact covers4922939to5054011 pr md (by omega) hi
private theorem joint3350075to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<33092057
  · exact covers3350075to4136507 pr md lo h
  · exact joint4136507to5054011 pr md (by omega) hi
private theorem joint2039355to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<26800601
  · exact joint2039355to3350075 pr md lo h
  · exact joint3350075to5054011 pr md (by omega) hi
theorem largeThrough40000000 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<16314841
  · exact joint190052to2039355 pr md lo h
  · exact joint2039355to5054011 pr md (by omega) hi
#print axioms largeThrough40000000
end PowerfulEuclid.PrimeFactorBound

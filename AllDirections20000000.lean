import DirectionInterval190052to695867
import DirectionInterval695867to892475
import DirectionInterval892475to1252923
import DirectionInterval1252923to2039355
import DirectionInterval2039355to2563643
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint190052to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<5566937
  · exact covers190052to695867 pr md lo h
  · exact covers695867to892475 pr md (by omega) hi
private theorem joint1252923to2563643 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10023385≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<16314841
  · exact covers1252923to2039355 pr md lo h
  · exact covers2039355to2563643 pr md (by omega) hi
private theorem joint892475to2563643 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 7139801≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<10023385
  · exact covers892475to1252923 pr md lo h
  · exact joint1252923to2563643 pr md (by omega) hi
theorem largeThrough20000000 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<7139801
  · exact joint190052to892475 pr md lo h
  · exact joint892475to2563643 pr md (by omega) hi
#print axioms largeThrough20000000
end PowerfulEuclid.PrimeFactorBound

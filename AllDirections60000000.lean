import DirectionInterval190052to695867
import DirectionInterval695867to892475
import DirectionInterval892475to1252923
import DirectionInterval1252923to2039355
import DirectionInterval2039355to2563643
import DirectionInterval2563643to3350075
import DirectionInterval3350075to4136507
import DirectionInterval4136507to4922939
import DirectionInterval4922939to5054011
import DirectionInterval5054011to5840443
import DirectionInterval5840443to6626875
import DirectionInterval6626875to7413307
import DirectionInterval7413307to7544379
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint695867to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5566937≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<7139801
  · exact covers695867to892475 pr md lo h
  · exact covers892475to1252923 pr md (by omega) hi
private theorem joint190052to1252923 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<10023385) : Excludes 3274878739 p := by
  by_cases h : p<5566937
  · exact covers190052to695867 pr md lo h
  · exact joint695867to1252923 pr md (by omega) hi
private theorem joint2039355to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<20509145
  · exact covers2039355to2563643 pr md lo h
  · exact covers2563643to3350075 pr md (by omega) hi
private theorem joint1252923to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10023385≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<16314841
  · exact covers1252923to2039355 pr md lo h
  · exact joint2039355to3350075 pr md (by omega) hi
private theorem joint190052to3350075 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<26800601) : Excludes 3274878739 p := by
  by_cases h : p<10023385
  · exact joint190052to1252923 pr md lo h
  · exact joint1252923to3350075 pr md (by omega) hi
private theorem joint4136507to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 33092057≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<39383513
  · exact covers4136507to4922939 pr md lo h
  · exact covers4922939to5054011 pr md (by omega) hi
private theorem joint3350075to5054011 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<40432089) : Excludes 3274878739 p := by
  by_cases h : p<33092057
  · exact covers3350075to4136507 pr md lo h
  · exact joint4136507to5054011 pr md (by omega) hi
private theorem joint5054011to6626875 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40432089≤p) (hi : p<53015001) : Excludes 3274878739 p := by
  by_cases h : p<46723545
  · exact covers5054011to5840443 pr md lo h
  · exact covers5840443to6626875 pr md (by omega) hi
private theorem joint6626875to7544379 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 53015001≤p) (hi : p<60355033) : Excludes 3274878739 p := by
  by_cases h : p<59306457
  · exact covers6626875to7413307 pr md lo h
  · exact covers7413307to7544379 pr md (by omega) hi
private theorem joint5054011to7544379 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40432089≤p) (hi : p<60355033) : Excludes 3274878739 p := by
  by_cases h : p<53015001
  · exact joint5054011to6626875 pr md lo h
  · exact joint6626875to7544379 pr md (by omega) hi
private theorem joint3350075to7544379 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 26800601≤p) (hi : p<60355033) : Excludes 3274878739 p := by
  by_cases h : p<40432089
  · exact joint3350075to5054011 pr md lo h
  · exact joint5054011to7544379 pr md (by omega) hi
theorem largeThrough60000000 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 1520417≤p) (hi : p<60355033) : Excludes 3274878739 p := by
  by_cases h : p<26800601
  · exact joint190052to3350075 pr md lo h
  · exact joint3350075to7544379 pr md (by omega) hi
#print axioms largeThrough60000000
end PowerfulEuclid.PrimeFactorBound

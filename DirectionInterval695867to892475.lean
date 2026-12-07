import QuarticDirection695867x16384
import QuarticDirection712251x16384
import QuarticDirection728635x16384
import QuarticDirection745019x16384
import QuarticDirection761403x16384
import QuarticDirection777787x16384
import QuarticDirection794171x16384
import QuarticDirection810555x16384
import QuarticDirection826939x16384
import QuarticDirection843323x16384
import QuarticDirection859707x16384
import QuarticDirection876091x16384
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint712251to745019 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5698009≤p) (hi : p<5960153) : Excludes 3274878739 p := by
  by_cases h : p<5829081
  · exact Direction.from712251 pr md lo h
  · exact Direction.from728635 pr md (by omega) hi
private theorem joint695867to745019 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5566937≤p) (hi : p<5960153) : Excludes 3274878739 p := by
  by_cases h : p<5698009
  · exact Direction.from695867 pr md lo h
  · exact joint712251to745019 pr md (by omega) hi
private theorem joint761403to794171 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6091225≤p) (hi : p<6353369) : Excludes 3274878739 p := by
  by_cases h : p<6222297
  · exact Direction.from761403 pr md lo h
  · exact Direction.from777787 pr md (by omega) hi
private theorem joint745019to794171 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5960153≤p) (hi : p<6353369) : Excludes 3274878739 p := by
  by_cases h : p<6091225
  · exact Direction.from745019 pr md lo h
  · exact joint761403to794171 pr md (by omega) hi
private theorem joint695867to794171 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5566937≤p) (hi : p<6353369) : Excludes 3274878739 p := by
  by_cases h : p<5960153
  · exact joint695867to745019 pr md lo h
  · exact joint745019to794171 pr md (by omega) hi
private theorem joint810555to843323 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6484441≤p) (hi : p<6746585) : Excludes 3274878739 p := by
  by_cases h : p<6615513
  · exact Direction.from810555 pr md lo h
  · exact Direction.from826939 pr md (by omega) hi
private theorem joint794171to843323 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6353369≤p) (hi : p<6746585) : Excludes 3274878739 p := by
  by_cases h : p<6484441
  · exact Direction.from794171 pr md lo h
  · exact joint810555to843323 pr md (by omega) hi
private theorem joint859707to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6877657≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<7008729
  · exact Direction.from859707 pr md lo h
  · exact Direction.from876091 pr md (by omega) hi
private theorem joint843323to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6746585≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<6877657
  · exact Direction.from843323 pr md lo h
  · exact joint859707to892475 pr md (by omega) hi
private theorem joint794171to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 6353369≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<6746585
  · exact joint794171to843323 pr md lo h
  · exact joint843323to892475 pr md (by omega) hi
theorem covers695867to892475 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 5566937≤p) (hi : p<7139801) : Excludes 3274878739 p := by
  by_cases h : p<6353369
  · exact joint695867to794171 pr md lo h
  · exact joint794171to892475 pr md (by omega) hi
#print axioms covers695867to892475
end PowerfulEuclid.PrimeFactorBound

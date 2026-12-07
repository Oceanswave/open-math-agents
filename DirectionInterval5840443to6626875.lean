import FastQuartic5840443x65536
import FastQuartic5905979x65536
import FastQuartic5971515x65536
import FastQuartic6037051x65536
import FastQuartic6102587x65536
import FastQuartic6168123x65536
import FastQuartic6233659x65536
import FastQuartic6299195x65536
import FastQuartic6364731x65536
import FastQuartic6430267x65536
import FastQuartic6495803x65536
import FastQuartic6561339x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint5905979to6037051 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 47247833≤p) (hi : p<48296409) : Excludes 3274878739 p := by
  by_cases h : p<47772121
  · exact Direction.fastFrom5905979 pr md lo h
  · exact Direction.fastFrom5971515 pr md (by omega) hi
private theorem joint5840443to6037051 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 46723545≤p) (hi : p<48296409) : Excludes 3274878739 p := by
  by_cases h : p<47247833
  · exact Direction.fastFrom5840443 pr md lo h
  · exact joint5905979to6037051 pr md (by omega) hi
private theorem joint6102587to6233659 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 48820697≤p) (hi : p<49869273) : Excludes 3274878739 p := by
  by_cases h : p<49344985
  · exact Direction.fastFrom6102587 pr md lo h
  · exact Direction.fastFrom6168123 pr md (by omega) hi
private theorem joint6037051to6233659 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 48296409≤p) (hi : p<49869273) : Excludes 3274878739 p := by
  by_cases h : p<48820697
  · exact Direction.fastFrom6037051 pr md lo h
  · exact joint6102587to6233659 pr md (by omega) hi
private theorem joint5840443to6233659 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 46723545≤p) (hi : p<49869273) : Excludes 3274878739 p := by
  by_cases h : p<48296409
  · exact joint5840443to6037051 pr md lo h
  · exact joint6037051to6233659 pr md (by omega) hi
private theorem joint6299195to6430267 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 50393561≤p) (hi : p<51442137) : Excludes 3274878739 p := by
  by_cases h : p<50917849
  · exact Direction.fastFrom6299195 pr md lo h
  · exact Direction.fastFrom6364731 pr md (by omega) hi
private theorem joint6233659to6430267 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 49869273≤p) (hi : p<51442137) : Excludes 3274878739 p := by
  by_cases h : p<50393561
  · exact Direction.fastFrom6233659 pr md lo h
  · exact joint6299195to6430267 pr md (by omega) hi
private theorem joint6495803to6626875 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 51966425≤p) (hi : p<53015001) : Excludes 3274878739 p := by
  by_cases h : p<52490713
  · exact Direction.fastFrom6495803 pr md lo h
  · exact Direction.fastFrom6561339 pr md (by omega) hi
private theorem joint6430267to6626875 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 51442137≤p) (hi : p<53015001) : Excludes 3274878739 p := by
  by_cases h : p<51966425
  · exact Direction.fastFrom6430267 pr md lo h
  · exact joint6495803to6626875 pr md (by omega) hi
private theorem joint6233659to6626875 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 49869273≤p) (hi : p<53015001) : Excludes 3274878739 p := by
  by_cases h : p<51442137
  · exact joint6233659to6430267 pr md lo h
  · exact joint6430267to6626875 pr md (by omega) hi
theorem covers5840443to6626875 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 46723545≤p) (hi : p<53015001) : Excludes 3274878739 p := by
  by_cases h : p<49869273
  · exact joint5840443to6233659 pr md lo h
  · exact joint6233659to6626875 pr md (by omega) hi
#print axioms covers5840443to6626875
end PowerfulEuclid.PrimeFactorBound

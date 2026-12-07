import FastQuartic5054011x65536
import FastQuartic5119547x65536
import FastQuartic5185083x65536
import FastQuartic5250619x65536
import FastQuartic5316155x65536
import FastQuartic5381691x65536
import FastQuartic5447227x65536
import FastQuartic5512763x65536
import FastQuartic5578299x65536
import FastQuartic5643835x65536
import FastQuartic5709371x65536
import FastQuartic5774907x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint5119547to5250619 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40956377≤p) (hi : p<42004953) : Excludes 3274878739 p := by
  by_cases h : p<41480665
  · exact Direction.fastFrom5119547 pr md lo h
  · exact Direction.fastFrom5185083 pr md (by omega) hi
private theorem joint5054011to5250619 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40432089≤p) (hi : p<42004953) : Excludes 3274878739 p := by
  by_cases h : p<40956377
  · exact Direction.fastFrom5054011 pr md lo h
  · exact joint5119547to5250619 pr md (by omega) hi
private theorem joint5316155to5447227 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 42529241≤p) (hi : p<43577817) : Excludes 3274878739 p := by
  by_cases h : p<43053529
  · exact Direction.fastFrom5316155 pr md lo h
  · exact Direction.fastFrom5381691 pr md (by omega) hi
private theorem joint5250619to5447227 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 42004953≤p) (hi : p<43577817) : Excludes 3274878739 p := by
  by_cases h : p<42529241
  · exact Direction.fastFrom5250619 pr md lo h
  · exact joint5316155to5447227 pr md (by omega) hi
private theorem joint5054011to5447227 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40432089≤p) (hi : p<43577817) : Excludes 3274878739 p := by
  by_cases h : p<42004953
  · exact joint5054011to5250619 pr md lo h
  · exact joint5250619to5447227 pr md (by omega) hi
private theorem joint5512763to5643835 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 44102105≤p) (hi : p<45150681) : Excludes 3274878739 p := by
  by_cases h : p<44626393
  · exact Direction.fastFrom5512763 pr md lo h
  · exact Direction.fastFrom5578299 pr md (by omega) hi
private theorem joint5447227to5643835 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 43577817≤p) (hi : p<45150681) : Excludes 3274878739 p := by
  by_cases h : p<44102105
  · exact Direction.fastFrom5447227 pr md lo h
  · exact joint5512763to5643835 pr md (by omega) hi
private theorem joint5709371to5840443 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 45674969≤p) (hi : p<46723545) : Excludes 3274878739 p := by
  by_cases h : p<46199257
  · exact Direction.fastFrom5709371 pr md lo h
  · exact Direction.fastFrom5774907 pr md (by omega) hi
private theorem joint5643835to5840443 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 45150681≤p) (hi : p<46723545) : Excludes 3274878739 p := by
  by_cases h : p<45674969
  · exact Direction.fastFrom5643835 pr md lo h
  · exact joint5709371to5840443 pr md (by omega) hi
private theorem joint5447227to5840443 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 43577817≤p) (hi : p<46723545) : Excludes 3274878739 p := by
  by_cases h : p<45150681
  · exact joint5447227to5643835 pr md lo h
  · exact joint5643835to5840443 pr md (by omega) hi
theorem covers5054011to5840443 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 40432089≤p) (hi : p<46723545) : Excludes 3274878739 p := by
  by_cases h : p<43577817
  · exact joint5054011to5447227 pr md lo h
  · exact joint5447227to5840443 pr md (by omega) hi
#print axioms covers5054011to5840443
end PowerfulEuclid.PrimeFactorBound

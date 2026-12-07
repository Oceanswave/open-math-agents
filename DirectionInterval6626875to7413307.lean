import FastQuartic6626875x65536
import FastQuartic6692411x65536
import FastQuartic6757947x65536
import FastQuartic6823483x65536
import FastQuartic6889019x65536
import FastQuartic6954555x65536
import FastQuartic7020091x65536
import FastQuartic7085627x65536
import FastQuartic7151163x65536
import FastQuartic7216699x65536
import FastQuartic7282235x65536
import FastQuartic7347771x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint6692411to6823483 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 53539289≤p) (hi : p<54587865) : Excludes 3274878739 p := by
  by_cases h : p<54063577
  · exact Direction.fastFrom6692411 pr md lo h
  · exact Direction.fastFrom6757947 pr md (by omega) hi
private theorem joint6626875to6823483 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 53015001≤p) (hi : p<54587865) : Excludes 3274878739 p := by
  by_cases h : p<53539289
  · exact Direction.fastFrom6626875 pr md lo h
  · exact joint6692411to6823483 pr md (by omega) hi
private theorem joint6889019to7020091 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 55112153≤p) (hi : p<56160729) : Excludes 3274878739 p := by
  by_cases h : p<55636441
  · exact Direction.fastFrom6889019 pr md lo h
  · exact Direction.fastFrom6954555 pr md (by omega) hi
private theorem joint6823483to7020091 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 54587865≤p) (hi : p<56160729) : Excludes 3274878739 p := by
  by_cases h : p<55112153
  · exact Direction.fastFrom6823483 pr md lo h
  · exact joint6889019to7020091 pr md (by omega) hi
private theorem joint6626875to7020091 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 53015001≤p) (hi : p<56160729) : Excludes 3274878739 p := by
  by_cases h : p<54587865
  · exact joint6626875to6823483 pr md lo h
  · exact joint6823483to7020091 pr md (by omega) hi
private theorem joint7085627to7216699 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 56685017≤p) (hi : p<57733593) : Excludes 3274878739 p := by
  by_cases h : p<57209305
  · exact Direction.fastFrom7085627 pr md lo h
  · exact Direction.fastFrom7151163 pr md (by omega) hi
private theorem joint7020091to7216699 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 56160729≤p) (hi : p<57733593) : Excludes 3274878739 p := by
  by_cases h : p<56685017
  · exact Direction.fastFrom7020091 pr md lo h
  · exact joint7085627to7216699 pr md (by omega) hi
private theorem joint7282235to7413307 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 58257881≤p) (hi : p<59306457) : Excludes 3274878739 p := by
  by_cases h : p<58782169
  · exact Direction.fastFrom7282235 pr md lo h
  · exact Direction.fastFrom7347771 pr md (by omega) hi
private theorem joint7216699to7413307 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 57733593≤p) (hi : p<59306457) : Excludes 3274878739 p := by
  by_cases h : p<58257881
  · exact Direction.fastFrom7216699 pr md lo h
  · exact joint7282235to7413307 pr md (by omega) hi
private theorem joint7020091to7413307 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 56160729≤p) (hi : p<59306457) : Excludes 3274878739 p := by
  by_cases h : p<57733593
  · exact joint7020091to7216699 pr md lo h
  · exact joint7216699to7413307 pr md (by omega) hi
theorem covers6626875to7413307 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 53015001≤p) (hi : p<59306457) : Excludes 3274878739 p := by
  by_cases h : p<56160729
  · exact joint6626875to7020091 pr md lo h
  · exact joint7020091to7413307 pr md (by omega) hi
#print axioms covers6626875to7413307
end PowerfulEuclid.PrimeFactorBound

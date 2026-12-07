import SixteenQuartic11090032x65536
import SixteenQuartic11155568x65536
import SixteenQuartic11221104x65536
import SixteenQuartic11286640x65536
import SixteenQuartic11352176x65536
import SixteenQuartic11417712x65536
import SixteenQuartic11483248x65536
import SixteenQuartic11548784x65536
import SixteenBandsTo177440513
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo185829121 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<185829121) : Excludes 3274878739 p := by
  by_cases hd : p<177440513
  · exact sixteenTo177440513 pr md lo hd
  by_cases h178489089 : p<178489089
  · exact Direction.sixteenFrom11090032 pr md (by omega) h178489089
  by_cases h179537665 : p<179537665
  · exact Direction.sixteenFrom11155568 pr md (by omega) h179537665
  by_cases h180586241 : p<180586241
  · exact Direction.sixteenFrom11221104 pr md (by omega) h180586241
  by_cases h181634817 : p<181634817
  · exact Direction.sixteenFrom11286640 pr md (by omega) h181634817
  by_cases h182683393 : p<182683393
  · exact Direction.sixteenFrom11352176 pr md (by omega) h182683393
  by_cases h183731969 : p<183731969
  · exact Direction.sixteenFrom11417712 pr md (by omega) h183731969
  by_cases h184780545 : p<184780545
  · exact Direction.sixteenFrom11483248 pr md (by omega) h184780545
  exact Direction.sixteenFrom11548784 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

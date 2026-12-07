import SixteenQuartic27342960x65536
import SixteenQuartic27408496x65536
import SixteenQuartic27474032x65536
import SixteenQuartic27539568x65536
import SixteenQuartic27605104x65536
import SixteenQuartic27670640x65536
import SixteenQuartic27736176x65536
import SixteenQuartic27801712x65536
import SixteenBandsTo437487361
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo445875969 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<445875969) : Excludes 3274878739 p := by
  by_cases hd : p<437487361
  · exact sixteenTo437487361 pr md lo hd
  by_cases h438535937 : p<438535937
  · exact Direction.sixteenFrom27342960 pr md (by omega) h438535937
  by_cases h439584513 : p<439584513
  · exact Direction.sixteenFrom27408496 pr md (by omega) h439584513
  by_cases h440633089 : p<440633089
  · exact Direction.sixteenFrom27474032 pr md (by omega) h440633089
  by_cases h441681665 : p<441681665
  · exact Direction.sixteenFrom27539568 pr md (by omega) h441681665
  by_cases h442730241 : p<442730241
  · exact Direction.sixteenFrom27605104 pr md (by omega) h442730241
  by_cases h443778817 : p<443778817
  · exact Direction.sixteenFrom27670640 pr md (by omega) h443778817
  by_cases h444827393 : p<444827393
  · exact Direction.sixteenFrom27736176 pr md (by omega) h444827393
  exact Direction.sixteenFrom27801712 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic12662896x65536
import SixteenQuartic12728432x65536
import SixteenQuartic12793968x65536
import SixteenQuartic12859504x65536
import SixteenQuartic12925040x65536
import SixteenQuartic12990576x65536
import SixteenQuartic13056112x65536
import SixteenQuartic13121648x65536
import SixteenBandsTo202606337
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo210994945 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<210994945) : Excludes 3274878739 p := by
  by_cases hd : p<202606337
  · exact sixteenTo202606337 pr md lo hd
  by_cases h203654913 : p<203654913
  · exact Direction.sixteenFrom12662896 pr md (by omega) h203654913
  by_cases h204703489 : p<204703489
  · exact Direction.sixteenFrom12728432 pr md (by omega) h204703489
  by_cases h205752065 : p<205752065
  · exact Direction.sixteenFrom12793968 pr md (by omega) h205752065
  by_cases h206800641 : p<206800641
  · exact Direction.sixteenFrom12859504 pr md (by omega) h206800641
  by_cases h207849217 : p<207849217
  · exact Direction.sixteenFrom12925040 pr md (by omega) h207849217
  by_cases h208897793 : p<208897793
  · exact Direction.sixteenFrom12990576 pr md (by omega) h208897793
  by_cases h209946369 : p<209946369
  · exact Direction.sixteenFrom13056112 pr md (by omega) h209946369
  exact Direction.sixteenFrom13121648 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic10565744x65536
import SixteenQuartic10631280x65536
import SixteenQuartic10696816x65536
import SixteenQuartic10762352x65536
import SixteenQuartic10827888x65536
import SixteenQuartic10893424x65536
import SixteenQuartic10958960x65536
import SixteenQuartic11024496x65536
import SixteenBandsTo169051905
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo177440513 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<177440513) : Excludes 3274878739 p := by
  by_cases hd : p<169051905
  · exact sixteenTo169051905 pr md lo hd
  by_cases h170100481 : p<170100481
  · exact Direction.sixteenFrom10565744 pr md (by omega) h170100481
  by_cases h171149057 : p<171149057
  · exact Direction.sixteenFrom10631280 pr md (by omega) h171149057
  by_cases h172197633 : p<172197633
  · exact Direction.sixteenFrom10696816 pr md (by omega) h172197633
  by_cases h173246209 : p<173246209
  · exact Direction.sixteenFrom10762352 pr md (by omega) h173246209
  by_cases h174294785 : p<174294785
  · exact Direction.sixteenFrom10827888 pr md (by omega) h174294785
  by_cases h175343361 : p<175343361
  · exact Direction.sixteenFrom10893424 pr md (by omega) h175343361
  by_cases h176391937 : p<176391937
  · exact Direction.sixteenFrom10958960 pr md (by omega) h176391937
  exact Direction.sixteenFrom11024496 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

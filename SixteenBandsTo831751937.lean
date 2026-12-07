import SixteenQuartic51460208x65536
import SixteenQuartic51525744x65536
import SixteenQuartic51591280x65536
import SixteenQuartic51656816x65536
import SixteenQuartic51722352x65536
import SixteenQuartic51787888x65536
import SixteenQuartic51853424x65536
import SixteenQuartic51918960x65536
import SixteenBandsTo823363329
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo831751937 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<831751937) : Excludes 3274878739 p := by
  by_cases hd : p<823363329
  · exact sixteenTo823363329 pr md lo hd
  by_cases h824411905 : p<824411905
  · exact Direction.sixteenFrom51460208 pr md (by omega) h824411905
  by_cases h825460481 : p<825460481
  · exact Direction.sixteenFrom51525744 pr md (by omega) h825460481
  by_cases h826509057 : p<826509057
  · exact Direction.sixteenFrom51591280 pr md (by omega) h826509057
  by_cases h827557633 : p<827557633
  · exact Direction.sixteenFrom51656816 pr md (by omega) h827557633
  by_cases h828606209 : p<828606209
  · exact Direction.sixteenFrom51722352 pr md (by omega) h828606209
  by_cases h829654785 : p<829654785
  · exact Direction.sixteenFrom51787888 pr md (by omega) h829654785
  by_cases h830703361 : p<830703361
  · exact Direction.sixteenFrom51853424 pr md (by omega) h830703361
  exact Direction.sixteenFrom51918960 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

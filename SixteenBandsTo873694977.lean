import SixteenQuartic54081648x65536
import SixteenQuartic54147184x65536
import SixteenQuartic54212720x65536
import SixteenQuartic54278256x65536
import SixteenQuartic54343792x65536
import SixteenQuartic54409328x65536
import SixteenQuartic54474864x65536
import SixteenQuartic54540400x65536
import SixteenBandsTo865306369
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo873694977 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<873694977) : Excludes 3274878739 p := by
  by_cases hd : p<865306369
  · exact sixteenTo865306369 pr md lo hd
  by_cases h866354945 : p<866354945
  · exact Direction.sixteenFrom54081648 pr md (by omega) h866354945
  by_cases h867403521 : p<867403521
  · exact Direction.sixteenFrom54147184 pr md (by omega) h867403521
  by_cases h868452097 : p<868452097
  · exact Direction.sixteenFrom54212720 pr md (by omega) h868452097
  by_cases h869500673 : p<869500673
  · exact Direction.sixteenFrom54278256 pr md (by omega) h869500673
  by_cases h870549249 : p<870549249
  · exact Direction.sixteenFrom54343792 pr md (by omega) h870549249
  by_cases h871597825 : p<871597825
  · exact Direction.sixteenFrom54409328 pr md (by omega) h871597825
  by_cases h872646401 : p<872646401
  · exact Direction.sixteenFrom54474864 pr md (by omega) h872646401
  exact Direction.sixteenFrom54540400 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

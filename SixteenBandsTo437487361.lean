import SixteenQuartic26818672x65536
import SixteenQuartic26884208x65536
import SixteenQuartic26949744x65536
import SixteenQuartic27015280x65536
import SixteenQuartic27080816x65536
import SixteenQuartic27146352x65536
import SixteenQuartic27211888x65536
import SixteenQuartic27277424x65536
import SixteenBandsTo429098753
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo437487361 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<437487361) : Excludes 3274878739 p := by
  by_cases hd : p<429098753
  · exact sixteenTo429098753 pr md lo hd
  by_cases h430147329 : p<430147329
  · exact Direction.sixteenFrom26818672 pr md (by omega) h430147329
  by_cases h431195905 : p<431195905
  · exact Direction.sixteenFrom26884208 pr md (by omega) h431195905
  by_cases h432244481 : p<432244481
  · exact Direction.sixteenFrom26949744 pr md (by omega) h432244481
  by_cases h433293057 : p<433293057
  · exact Direction.sixteenFrom27015280 pr md (by omega) h433293057
  by_cases h434341633 : p<434341633
  · exact Direction.sixteenFrom27080816 pr md (by omega) h434341633
  by_cases h435390209 : p<435390209
  · exact Direction.sixteenFrom27146352 pr md (by omega) h435390209
  by_cases h436438785 : p<436438785
  · exact Direction.sixteenFrom27211888 pr md (by omega) h436438785
  exact Direction.sixteenFrom27277424 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic43071600x65536
import SixteenQuartic43137136x65536
import SixteenQuartic43202672x65536
import SixteenQuartic43268208x65536
import SixteenQuartic43333744x65536
import SixteenQuartic43399280x65536
import SixteenQuartic43464816x65536
import SixteenQuartic43530352x65536
import SixteenBandsTo689145601
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo697534209 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<697534209) : Excludes 3274878739 p := by
  by_cases hd : p<689145601
  · exact sixteenTo689145601 pr md lo hd
  by_cases h690194177 : p<690194177
  · exact Direction.sixteenFrom43071600 pr md (by omega) h690194177
  by_cases h691242753 : p<691242753
  · exact Direction.sixteenFrom43137136 pr md (by omega) h691242753
  by_cases h692291329 : p<692291329
  · exact Direction.sixteenFrom43202672 pr md (by omega) h692291329
  by_cases h693339905 : p<693339905
  · exact Direction.sixteenFrom43268208 pr md (by omega) h693339905
  by_cases h694388481 : p<694388481
  · exact Direction.sixteenFrom43333744 pr md (by omega) h694388481
  by_cases h695437057 : p<695437057
  · exact Direction.sixteenFrom43399280 pr md (by omega) h695437057
  by_cases h696485633 : p<696485633
  · exact Direction.sixteenFrom43464816 pr md (by omega) h696485633
  exact Direction.sixteenFrom43530352 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

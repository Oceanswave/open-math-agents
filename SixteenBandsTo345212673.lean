import SixteenQuartic21051504x65536
import SixteenQuartic21117040x65536
import SixteenQuartic21182576x65536
import SixteenQuartic21248112x65536
import SixteenQuartic21313648x65536
import SixteenQuartic21379184x65536
import SixteenQuartic21444720x65536
import SixteenQuartic21510256x65536
import SixteenBandsTo336824065
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo345212673 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<345212673) : Excludes 3274878739 p := by
  by_cases hd : p<336824065
  · exact sixteenTo336824065 pr md lo hd
  by_cases h337872641 : p<337872641
  · exact Direction.sixteenFrom21051504 pr md (by omega) h337872641
  by_cases h338921217 : p<338921217
  · exact Direction.sixteenFrom21117040 pr md (by omega) h338921217
  by_cases h339969793 : p<339969793
  · exact Direction.sixteenFrom21182576 pr md (by omega) h339969793
  by_cases h341018369 : p<341018369
  · exact Direction.sixteenFrom21248112 pr md (by omega) h341018369
  by_cases h342066945 : p<342066945
  · exact Direction.sixteenFrom21313648 pr md (by omega) h342066945
  by_cases h343115521 : p<343115521
  · exact Direction.sixteenFrom21379184 pr md (by omega) h343115521
  by_cases h344164097 : p<344164097
  · exact Direction.sixteenFrom21444720 pr md (by omega) h344164097
  exact Direction.sixteenFrom21510256 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic53557360x65536
import SixteenQuartic53622896x65536
import SixteenQuartic53688432x65536
import SixteenQuartic53753968x65536
import SixteenQuartic53819504x65536
import SixteenQuartic53885040x65536
import SixteenQuartic53950576x65536
import SixteenQuartic54016112x65536
import SixteenBandsTo856917761
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo865306369 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<865306369) : Excludes 3274878739 p := by
  by_cases hd : p<856917761
  · exact sixteenTo856917761 pr md lo hd
  by_cases h857966337 : p<857966337
  · exact Direction.sixteenFrom53557360 pr md (by omega) h857966337
  by_cases h859014913 : p<859014913
  · exact Direction.sixteenFrom53622896 pr md (by omega) h859014913
  by_cases h860063489 : p<860063489
  · exact Direction.sixteenFrom53688432 pr md (by omega) h860063489
  by_cases h861112065 : p<861112065
  · exact Direction.sixteenFrom53753968 pr md (by omega) h861112065
  by_cases h862160641 : p<862160641
  · exact Direction.sixteenFrom53819504 pr md (by omega) h862160641
  by_cases h863209217 : p<863209217
  · exact Direction.sixteenFrom53885040 pr md (by omega) h863209217
  by_cases h864257793 : p<864257793
  · exact Direction.sixteenFrom53950576 pr md (by omega) h864257793
  exact Direction.sixteenFrom54016112 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

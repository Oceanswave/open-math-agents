import SixteenQuartic45168752x65536
import SixteenQuartic45234288x65536
import SixteenQuartic45299824x65536
import SixteenQuartic45365360x65536
import SixteenQuartic45430896x65536
import SixteenQuartic45496432x65536
import SixteenQuartic45561968x65536
import SixteenQuartic45627504x65536
import SixteenBandsTo722700033
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo731088641 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<731088641) : Excludes 3274878739 p := by
  by_cases hd : p<722700033
  · exact sixteenTo722700033 pr md lo hd
  by_cases h723748609 : p<723748609
  · exact Direction.sixteenFrom45168752 pr md (by omega) h723748609
  by_cases h724797185 : p<724797185
  · exact Direction.sixteenFrom45234288 pr md (by omega) h724797185
  by_cases h725845761 : p<725845761
  · exact Direction.sixteenFrom45299824 pr md (by omega) h725845761
  by_cases h726894337 : p<726894337
  · exact Direction.sixteenFrom45365360 pr md (by omega) h726894337
  by_cases h727942913 : p<727942913
  · exact Direction.sixteenFrom45430896 pr md (by omega) h727942913
  by_cases h728991489 : p<728991489
  · exact Direction.sixteenFrom45496432 pr md (by omega) h728991489
  by_cases h730040065 : p<730040065
  · exact Direction.sixteenFrom45561968 pr md (by omega) h730040065
  exact Direction.sixteenFrom45627504 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

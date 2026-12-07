import SixteenQuartic12138608x65536
import SixteenQuartic12204144x65536
import SixteenQuartic12269680x65536
import SixteenQuartic12335216x65536
import SixteenQuartic12400752x65536
import SixteenQuartic12466288x65536
import SixteenQuartic12531824x65536
import SixteenQuartic12597360x65536
import SixteenBandsTo194217729
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo202606337 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<202606337) : Excludes 3274878739 p := by
  by_cases hd : p<194217729
  · exact sixteenTo194217729 pr md lo hd
  by_cases h195266305 : p<195266305
  · exact Direction.sixteenFrom12138608 pr md (by omega) h195266305
  by_cases h196314881 : p<196314881
  · exact Direction.sixteenFrom12204144 pr md (by omega) h196314881
  by_cases h197363457 : p<197363457
  · exact Direction.sixteenFrom12269680 pr md (by omega) h197363457
  by_cases h198412033 : p<198412033
  · exact Direction.sixteenFrom12335216 pr md (by omega) h198412033
  by_cases h199460609 : p<199460609
  · exact Direction.sixteenFrom12400752 pr md (by omega) h199460609
  by_cases h200509185 : p<200509185
  · exact Direction.sixteenFrom12466288 pr md (by omega) h200509185
  by_cases h201557761 : p<201557761
  · exact Direction.sixteenFrom12531824 pr md (by omega) h201557761
  exact Direction.sixteenFrom12597360 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

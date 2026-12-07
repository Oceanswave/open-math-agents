import SixteenQuartic36255856x65536
import SixteenQuartic36321392x65536
import SixteenQuartic36386928x65536
import SixteenQuartic36452464x65536
import SixteenQuartic36518000x65536
import SixteenQuartic36583536x65536
import SixteenQuartic36649072x65536
import SixteenQuartic36714608x65536
import SixteenBandsTo580093697
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo588482305 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<588482305) : Excludes 3274878739 p := by
  by_cases hd : p<580093697
  · exact sixteenTo580093697 pr md lo hd
  by_cases h581142273 : p<581142273
  · exact Direction.sixteenFrom36255856 pr md (by omega) h581142273
  by_cases h582190849 : p<582190849
  · exact Direction.sixteenFrom36321392 pr md (by omega) h582190849
  by_cases h583239425 : p<583239425
  · exact Direction.sixteenFrom36386928 pr md (by omega) h583239425
  by_cases h584288001 : p<584288001
  · exact Direction.sixteenFrom36452464 pr md (by omega) h584288001
  by_cases h585336577 : p<585336577
  · exact Direction.sixteenFrom36518000 pr md (by omega) h585336577
  by_cases h586385153 : p<586385153
  · exact Direction.sixteenFrom36583536 pr md (by omega) h586385153
  by_cases h587433729 : p<587433729
  · exact Direction.sixteenFrom36649072 pr md (by omega) h587433729
  exact Direction.sixteenFrom36714608 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

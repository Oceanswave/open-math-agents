import SixteenQuartic11614320x65536
import SixteenQuartic11679856x65536
import SixteenQuartic11745392x65536
import SixteenQuartic11810928x65536
import SixteenQuartic11876464x65536
import SixteenQuartic11942000x65536
import SixteenQuartic12007536x65536
import SixteenQuartic12073072x65536
import SixteenBandsTo185829121
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo194217729 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<194217729) : Excludes 3274878739 p := by
  by_cases hd : p<185829121
  · exact sixteenTo185829121 pr md lo hd
  by_cases h186877697 : p<186877697
  · exact Direction.sixteenFrom11614320 pr md (by omega) h186877697
  by_cases h187926273 : p<187926273
  · exact Direction.sixteenFrom11679856 pr md (by omega) h187926273
  by_cases h188974849 : p<188974849
  · exact Direction.sixteenFrom11745392 pr md (by omega) h188974849
  by_cases h190023425 : p<190023425
  · exact Direction.sixteenFrom11810928 pr md (by omega) h190023425
  by_cases h191072001 : p<191072001
  · exact Direction.sixteenFrom11876464 pr md (by omega) h191072001
  by_cases h192120577 : p<192120577
  · exact Direction.sixteenFrom11942000 pr md (by omega) h192120577
  by_cases h193169153 : p<193169153
  · exact Direction.sixteenFrom12007536 pr md (by omega) h193169153
  exact Direction.sixteenFrom12073072 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

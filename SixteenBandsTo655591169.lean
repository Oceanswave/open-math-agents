import SixteenQuartic40450160x65536
import SixteenQuartic40515696x65536
import SixteenQuartic40581232x65536
import SixteenQuartic40646768x65536
import SixteenQuartic40712304x65536
import SixteenQuartic40777840x65536
import SixteenQuartic40843376x65536
import SixteenQuartic40908912x65536
import SixteenBandsTo647202561
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo655591169 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<655591169) : Excludes 3274878739 p := by
  by_cases hd : p<647202561
  · exact sixteenTo647202561 pr md lo hd
  by_cases h648251137 : p<648251137
  · exact Direction.sixteenFrom40450160 pr md (by omega) h648251137
  by_cases h649299713 : p<649299713
  · exact Direction.sixteenFrom40515696 pr md (by omega) h649299713
  by_cases h650348289 : p<650348289
  · exact Direction.sixteenFrom40581232 pr md (by omega) h650348289
  by_cases h651396865 : p<651396865
  · exact Direction.sixteenFrom40646768 pr md (by omega) h651396865
  by_cases h652445441 : p<652445441
  · exact Direction.sixteenFrom40712304 pr md (by omega) h652445441
  by_cases h653494017 : p<653494017
  · exact Direction.sixteenFrom40777840 pr md (by omega) h653494017
  by_cases h654542593 : p<654542593
  · exact Direction.sixteenFrom40843376 pr md (by omega) h654542593
  exact Direction.sixteenFrom40908912 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

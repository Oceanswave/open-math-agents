import SixteenQuartic55654512x65536
import SixteenQuartic55720048x65536
import SixteenQuartic55785584x65536
import SixteenQuartic55851120x65536
import SixteenQuartic55916656x65536
import SixteenQuartic55982192x65536
import SixteenQuartic56047728x65536
import SixteenQuartic56113264x65536
import SixteenBandsTo890472193
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo898860801 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<898860801) : Excludes 3274878739 p := by
  by_cases hd : p<890472193
  · exact sixteenTo890472193 pr md lo hd
  by_cases h891520769 : p<891520769
  · exact Direction.sixteenFrom55654512 pr md (by omega) h891520769
  by_cases h892569345 : p<892569345
  · exact Direction.sixteenFrom55720048 pr md (by omega) h892569345
  by_cases h893617921 : p<893617921
  · exact Direction.sixteenFrom55785584 pr md (by omega) h893617921
  by_cases h894666497 : p<894666497
  · exact Direction.sixteenFrom55851120 pr md (by omega) h894666497
  by_cases h895715073 : p<895715073
  · exact Direction.sixteenFrom55916656 pr md (by omega) h895715073
  by_cases h896763649 : p<896763649
  · exact Direction.sixteenFrom55982192 pr md (by omega) h896763649
  by_cases h897812225 : p<897812225
  · exact Direction.sixteenFrom56047728 pr md (by omega) h897812225
  exact Direction.sixteenFrom56113264 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

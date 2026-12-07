import SixteenQuartic53033072x65536
import SixteenQuartic53098608x65536
import SixteenQuartic53164144x65536
import SixteenQuartic53229680x65536
import SixteenQuartic53295216x65536
import SixteenQuartic53360752x65536
import SixteenQuartic53426288x65536
import SixteenQuartic53491824x65536
import SixteenBandsTo848529153
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo856917761 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<856917761) : Excludes 3274878739 p := by
  by_cases hd : p<848529153
  · exact sixteenTo848529153 pr md lo hd
  by_cases h849577729 : p<849577729
  · exact Direction.sixteenFrom53033072 pr md (by omega) h849577729
  by_cases h850626305 : p<850626305
  · exact Direction.sixteenFrom53098608 pr md (by omega) h850626305
  by_cases h851674881 : p<851674881
  · exact Direction.sixteenFrom53164144 pr md (by omega) h851674881
  by_cases h852723457 : p<852723457
  · exact Direction.sixteenFrom53229680 pr md (by omega) h852723457
  by_cases h853772033 : p<853772033
  · exact Direction.sixteenFrom53295216 pr md (by omega) h853772033
  by_cases h854820609 : p<854820609
  · exact Direction.sixteenFrom53360752 pr md (by omega) h854820609
  by_cases h855869185 : p<855869185
  · exact Direction.sixteenFrom53426288 pr md (by omega) h855869185
  exact Direction.sixteenFrom53491824 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

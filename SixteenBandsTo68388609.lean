import SixteenQuartic3750000x65536
import SixteenQuartic3815536x65536
import SixteenQuartic3881072x65536
import SixteenQuartic3946608x65536
import SixteenQuartic4012144x65536
import SixteenQuartic4077680x65536
import SixteenQuartic4143216x65536
import SixteenQuartic4208752x65536
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo68388609 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<68388609) : Excludes 3274878739 p := by
  by_cases h61048577 : p<61048577
  · exact Direction.sixteenFrom3750000 pr md (by omega) h61048577
  by_cases h62097153 : p<62097153
  · exact Direction.sixteenFrom3815536 pr md (by omega) h62097153
  by_cases h63145729 : p<63145729
  · exact Direction.sixteenFrom3881072 pr md (by omega) h63145729
  by_cases h64194305 : p<64194305
  · exact Direction.sixteenFrom3946608 pr md (by omega) h64194305
  by_cases h65242881 : p<65242881
  · exact Direction.sixteenFrom4012144 pr md (by omega) h65242881
  by_cases h66291457 : p<66291457
  · exact Direction.sixteenFrom4077680 pr md (by omega) h66291457
  by_cases h67340033 : p<67340033
  · exact Direction.sixteenFrom4143216 pr md (by omega) h67340033
  exact Direction.sixteenFrom4208752 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

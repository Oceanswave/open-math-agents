import SixteenQuartic46217328x65536
import SixteenQuartic46282864x65536
import SixteenQuartic46348400x65536
import SixteenQuartic46413936x65536
import SixteenQuartic46479472x65536
import SixteenQuartic46545008x65536
import SixteenQuartic46610544x65536
import SixteenQuartic46676080x65536
import SixteenBandsTo739477249
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo747865857 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<747865857) : Excludes 3274878739 p := by
  by_cases hd : p<739477249
  · exact sixteenTo739477249 pr md lo hd
  by_cases h740525825 : p<740525825
  · exact Direction.sixteenFrom46217328 pr md (by omega) h740525825
  by_cases h741574401 : p<741574401
  · exact Direction.sixteenFrom46282864 pr md (by omega) h741574401
  by_cases h742622977 : p<742622977
  · exact Direction.sixteenFrom46348400 pr md (by omega) h742622977
  by_cases h743671553 : p<743671553
  · exact Direction.sixteenFrom46413936 pr md (by omega) h743671553
  by_cases h744720129 : p<744720129
  · exact Direction.sixteenFrom46479472 pr md (by omega) h744720129
  by_cases h745768705 : p<745768705
  · exact Direction.sixteenFrom46545008 pr md (by omega) h745768705
  by_cases h746817281 : p<746817281
  · exact Direction.sixteenFrom46610544 pr md (by omega) h746817281
  exact Direction.sixteenFrom46676080 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

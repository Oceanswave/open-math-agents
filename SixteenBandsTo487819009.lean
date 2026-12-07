import SixteenQuartic29964400x65536
import SixteenQuartic30029936x65536
import SixteenQuartic30095472x65536
import SixteenQuartic30161008x65536
import SixteenQuartic30226544x65536
import SixteenQuartic30292080x65536
import SixteenQuartic30357616x65536
import SixteenQuartic30423152x65536
import SixteenBandsTo479430401
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo487819009 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<487819009) : Excludes 3274878739 p := by
  by_cases hd : p<479430401
  · exact sixteenTo479430401 pr md lo hd
  by_cases h480478977 : p<480478977
  · exact Direction.sixteenFrom29964400 pr md (by omega) h480478977
  by_cases h481527553 : p<481527553
  · exact Direction.sixteenFrom30029936 pr md (by omega) h481527553
  by_cases h482576129 : p<482576129
  · exact Direction.sixteenFrom30095472 pr md (by omega) h482576129
  by_cases h483624705 : p<483624705
  · exact Direction.sixteenFrom30161008 pr md (by omega) h483624705
  by_cases h484673281 : p<484673281
  · exact Direction.sixteenFrom30226544 pr md (by omega) h484673281
  by_cases h485721857 : p<485721857
  · exact Direction.sixteenFrom30292080 pr md (by omega) h485721857
  by_cases h486770433 : p<486770433
  · exact Direction.sixteenFrom30357616 pr md (by omega) h486770433
  exact Direction.sixteenFrom30423152 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

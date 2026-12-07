import SixteenQuartic21575792x65536
import SixteenQuartic21641328x65536
import SixteenQuartic21706864x65536
import SixteenQuartic21772400x65536
import SixteenQuartic21837936x65536
import SixteenQuartic21903472x65536
import SixteenQuartic21969008x65536
import SixteenQuartic22034544x65536
import SixteenBandsTo345212673
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo353601281 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<353601281) : Excludes 3274878739 p := by
  by_cases hd : p<345212673
  · exact sixteenTo345212673 pr md lo hd
  by_cases h346261249 : p<346261249
  · exact Direction.sixteenFrom21575792 pr md (by omega) h346261249
  by_cases h347309825 : p<347309825
  · exact Direction.sixteenFrom21641328 pr md (by omega) h347309825
  by_cases h348358401 : p<348358401
  · exact Direction.sixteenFrom21706864 pr md (by omega) h348358401
  by_cases h349406977 : p<349406977
  · exact Direction.sixteenFrom21772400 pr md (by omega) h349406977
  by_cases h350455553 : p<350455553
  · exact Direction.sixteenFrom21837936 pr md (by omega) h350455553
  by_cases h351504129 : p<351504129
  · exact Direction.sixteenFrom21903472 pr md (by omega) h351504129
  by_cases h352552705 : p<352552705
  · exact Direction.sixteenFrom21969008 pr md (by omega) h352552705
  exact Direction.sixteenFrom22034544 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

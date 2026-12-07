import SixteenQuartic47790192x65536
import SixteenQuartic47855728x65536
import SixteenQuartic47921264x65536
import SixteenQuartic47986800x65536
import SixteenQuartic48052336x65536
import SixteenQuartic48117872x65536
import SixteenQuartic48183408x65536
import SixteenQuartic48248944x65536
import SixteenBandsTo764643073
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo773031681 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<773031681) : Excludes 3274878739 p := by
  by_cases hd : p<764643073
  · exact sixteenTo764643073 pr md lo hd
  by_cases h765691649 : p<765691649
  · exact Direction.sixteenFrom47790192 pr md (by omega) h765691649
  by_cases h766740225 : p<766740225
  · exact Direction.sixteenFrom47855728 pr md (by omega) h766740225
  by_cases h767788801 : p<767788801
  · exact Direction.sixteenFrom47921264 pr md (by omega) h767788801
  by_cases h768837377 : p<768837377
  · exact Direction.sixteenFrom47986800 pr md (by omega) h768837377
  by_cases h769885953 : p<769885953
  · exact Direction.sixteenFrom48052336 pr md (by omega) h769885953
  by_cases h770934529 : p<770934529
  · exact Direction.sixteenFrom48117872 pr md (by omega) h770934529
  by_cases h771983105 : p<771983105
  · exact Direction.sixteenFrom48183408 pr md (by omega) h771983105
  exact Direction.sixteenFrom48248944 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

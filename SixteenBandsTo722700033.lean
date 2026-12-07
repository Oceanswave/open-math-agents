import SixteenQuartic44644464x65536
import SixteenQuartic44710000x65536
import SixteenQuartic44775536x65536
import SixteenQuartic44841072x65536
import SixteenQuartic44906608x65536
import SixteenQuartic44972144x65536
import SixteenQuartic45037680x65536
import SixteenQuartic45103216x65536
import SixteenBandsTo714311425
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo722700033 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<722700033) : Excludes 3274878739 p := by
  by_cases hd : p<714311425
  · exact sixteenTo714311425 pr md lo hd
  by_cases h715360001 : p<715360001
  · exact Direction.sixteenFrom44644464 pr md (by omega) h715360001
  by_cases h716408577 : p<716408577
  · exact Direction.sixteenFrom44710000 pr md (by omega) h716408577
  by_cases h717457153 : p<717457153
  · exact Direction.sixteenFrom44775536 pr md (by omega) h717457153
  by_cases h718505729 : p<718505729
  · exact Direction.sixteenFrom44841072 pr md (by omega) h718505729
  by_cases h719554305 : p<719554305
  · exact Direction.sixteenFrom44906608 pr md (by omega) h719554305
  by_cases h720602881 : p<720602881
  · exact Direction.sixteenFrom44972144 pr md (by omega) h720602881
  by_cases h721651457 : p<721651457
  · exact Direction.sixteenFrom45037680 pr md (by omega) h721651457
  exact Direction.sixteenFrom45103216 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

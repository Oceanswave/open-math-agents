import SixteenQuartic13711472x65536
import SixteenQuartic13777008x65536
import SixteenQuartic13842544x65536
import SixteenQuartic13908080x65536
import SixteenQuartic13973616x65536
import SixteenQuartic14039152x65536
import SixteenQuartic14104688x65536
import SixteenQuartic14170224x65536
import SixteenBandsTo219383553
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo227772161 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<227772161) : Excludes 3274878739 p := by
  by_cases hd : p<219383553
  · exact sixteenTo219383553 pr md lo hd
  by_cases h220432129 : p<220432129
  · exact Direction.sixteenFrom13711472 pr md (by omega) h220432129
  by_cases h221480705 : p<221480705
  · exact Direction.sixteenFrom13777008 pr md (by omega) h221480705
  by_cases h222529281 : p<222529281
  · exact Direction.sixteenFrom13842544 pr md (by omega) h222529281
  by_cases h223577857 : p<223577857
  · exact Direction.sixteenFrom13908080 pr md (by omega) h223577857
  by_cases h224626433 : p<224626433
  · exact Direction.sixteenFrom13973616 pr md (by omega) h224626433
  by_cases h225675009 : p<225675009
  · exact Direction.sixteenFrom14039152 pr md (by omega) h225675009
  by_cases h226723585 : p<226723585
  · exact Direction.sixteenFrom14104688 pr md (by omega) h226723585
  exact Direction.sixteenFrom14170224 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

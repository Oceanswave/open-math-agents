import SixteenQuartic15284336x65536
import SixteenQuartic15349872x65536
import SixteenQuartic15415408x65536
import SixteenQuartic15480944x65536
import SixteenQuartic15546480x65536
import SixteenQuartic15612016x65536
import SixteenQuartic15677552x65536
import SixteenQuartic15743088x65536
import SixteenBandsTo244549377
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo252937985 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<252937985) : Excludes 3274878739 p := by
  by_cases hd : p<244549377
  · exact sixteenTo244549377 pr md lo hd
  by_cases h245597953 : p<245597953
  · exact Direction.sixteenFrom15284336 pr md (by omega) h245597953
  by_cases h246646529 : p<246646529
  · exact Direction.sixteenFrom15349872 pr md (by omega) h246646529
  by_cases h247695105 : p<247695105
  · exact Direction.sixteenFrom15415408 pr md (by omega) h247695105
  by_cases h248743681 : p<248743681
  · exact Direction.sixteenFrom15480944 pr md (by omega) h248743681
  by_cases h249792257 : p<249792257
  · exact Direction.sixteenFrom15546480 pr md (by omega) h249792257
  by_cases h250840833 : p<250840833
  · exact Direction.sixteenFrom15612016 pr md (by omega) h250840833
  by_cases h251889409 : p<251889409
  · exact Direction.sixteenFrom15677552 pr md (by omega) h251889409
  exact Direction.sixteenFrom15743088 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

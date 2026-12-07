import SixteenQuartic42547312x65536
import SixteenQuartic42612848x65536
import SixteenQuartic42678384x65536
import SixteenQuartic42743920x65536
import SixteenQuartic42809456x65536
import SixteenQuartic42874992x65536
import SixteenQuartic42940528x65536
import SixteenQuartic43006064x65536
import SixteenBandsTo680756993
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo689145601 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<689145601) : Excludes 3274878739 p := by
  by_cases hd : p<680756993
  · exact sixteenTo680756993 pr md lo hd
  by_cases h681805569 : p<681805569
  · exact Direction.sixteenFrom42547312 pr md (by omega) h681805569
  by_cases h682854145 : p<682854145
  · exact Direction.sixteenFrom42612848 pr md (by omega) h682854145
  by_cases h683902721 : p<683902721
  · exact Direction.sixteenFrom42678384 pr md (by omega) h683902721
  by_cases h684951297 : p<684951297
  · exact Direction.sixteenFrom42743920 pr md (by omega) h684951297
  by_cases h685999873 : p<685999873
  · exact Direction.sixteenFrom42809456 pr md (by omega) h685999873
  by_cases h687048449 : p<687048449
  · exact Direction.sixteenFrom42874992 pr md (by omega) h687048449
  by_cases h688097025 : p<688097025
  · exact Direction.sixteenFrom42940528 pr md (by omega) h688097025
  exact Direction.sixteenFrom43006064 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

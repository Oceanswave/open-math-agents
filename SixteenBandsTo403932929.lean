import SixteenQuartic24721520x65536
import SixteenQuartic24787056x65536
import SixteenQuartic24852592x65536
import SixteenQuartic24918128x65536
import SixteenQuartic24983664x65536
import SixteenQuartic25049200x65536
import SixteenQuartic25114736x65536
import SixteenQuartic25180272x65536
import SixteenBandsTo395544321
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo403932929 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<403932929) : Excludes 3274878739 p := by
  by_cases hd : p<395544321
  · exact sixteenTo395544321 pr md lo hd
  by_cases h396592897 : p<396592897
  · exact Direction.sixteenFrom24721520 pr md (by omega) h396592897
  by_cases h397641473 : p<397641473
  · exact Direction.sixteenFrom24787056 pr md (by omega) h397641473
  by_cases h398690049 : p<398690049
  · exact Direction.sixteenFrom24852592 pr md (by omega) h398690049
  by_cases h399738625 : p<399738625
  · exact Direction.sixteenFrom24918128 pr md (by omega) h399738625
  by_cases h400787201 : p<400787201
  · exact Direction.sixteenFrom24983664 pr md (by omega) h400787201
  by_cases h401835777 : p<401835777
  · exact Direction.sixteenFrom25049200 pr md (by omega) h401835777
  by_cases h402884353 : p<402884353
  · exact Direction.sixteenFrom25114736 pr md (by omega) h402884353
  exact Direction.sixteenFrom25180272 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

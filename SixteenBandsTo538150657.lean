import SixteenQuartic33110128x65536
import SixteenQuartic33175664x65536
import SixteenQuartic33241200x65536
import SixteenQuartic33306736x65536
import SixteenQuartic33372272x65536
import SixteenQuartic33437808x65536
import SixteenQuartic33503344x65536
import SixteenQuartic33568880x65536
import SixteenBandsTo529762049
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo538150657 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<538150657) : Excludes 3274878739 p := by
  by_cases hd : p<529762049
  · exact sixteenTo529762049 pr md lo hd
  by_cases h530810625 : p<530810625
  · exact Direction.sixteenFrom33110128 pr md (by omega) h530810625
  by_cases h531859201 : p<531859201
  · exact Direction.sixteenFrom33175664 pr md (by omega) h531859201
  by_cases h532907777 : p<532907777
  · exact Direction.sixteenFrom33241200 pr md (by omega) h532907777
  by_cases h533956353 : p<533956353
  · exact Direction.sixteenFrom33306736 pr md (by omega) h533956353
  by_cases h535004929 : p<535004929
  · exact Direction.sixteenFrom33372272 pr md (by omega) h535004929
  by_cases h536053505 : p<536053505
  · exact Direction.sixteenFrom33437808 pr md (by omega) h536053505
  by_cases h537102081 : p<537102081
  · exact Direction.sixteenFrom33503344 pr md (by omega) h537102081
  exact Direction.sixteenFrom33568880 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

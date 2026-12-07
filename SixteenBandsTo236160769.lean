import SixteenQuartic14235760x65536
import SixteenQuartic14301296x65536
import SixteenQuartic14366832x65536
import SixteenQuartic14432368x65536
import SixteenQuartic14497904x65536
import SixteenQuartic14563440x65536
import SixteenQuartic14628976x65536
import SixteenQuartic14694512x65536
import SixteenBandsTo227772161
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo236160769 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<236160769) : Excludes 3274878739 p := by
  by_cases hd : p<227772161
  · exact sixteenTo227772161 pr md lo hd
  by_cases h228820737 : p<228820737
  · exact Direction.sixteenFrom14235760 pr md (by omega) h228820737
  by_cases h229869313 : p<229869313
  · exact Direction.sixteenFrom14301296 pr md (by omega) h229869313
  by_cases h230917889 : p<230917889
  · exact Direction.sixteenFrom14366832 pr md (by omega) h230917889
  by_cases h231966465 : p<231966465
  · exact Direction.sixteenFrom14432368 pr md (by omega) h231966465
  by_cases h233015041 : p<233015041
  · exact Direction.sixteenFrom14497904 pr md (by omega) h233015041
  by_cases h234063617 : p<234063617
  · exact Direction.sixteenFrom14563440 pr md (by omega) h234063617
  by_cases h235112193 : p<235112193
  · exact Direction.sixteenFrom14628976 pr md (by omega) h235112193
  exact Direction.sixteenFrom14694512 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

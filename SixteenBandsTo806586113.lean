import SixteenQuartic49887344x65536
import SixteenQuartic49952880x65536
import SixteenQuartic50018416x65536
import SixteenQuartic50083952x65536
import SixteenQuartic50149488x65536
import SixteenQuartic50215024x65536
import SixteenQuartic50280560x65536
import SixteenQuartic50346096x65536
import SixteenBandsTo798197505
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo806586113 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<806586113) : Excludes 3274878739 p := by
  by_cases hd : p<798197505
  · exact sixteenTo798197505 pr md lo hd
  by_cases h799246081 : p<799246081
  · exact Direction.sixteenFrom49887344 pr md (by omega) h799246081
  by_cases h800294657 : p<800294657
  · exact Direction.sixteenFrom49952880 pr md (by omega) h800294657
  by_cases h801343233 : p<801343233
  · exact Direction.sixteenFrom50018416 pr md (by omega) h801343233
  by_cases h802391809 : p<802391809
  · exact Direction.sixteenFrom50083952 pr md (by omega) h802391809
  by_cases h803440385 : p<803440385
  · exact Direction.sixteenFrom50149488 pr md (by omega) h803440385
  by_cases h804488961 : p<804488961
  · exact Direction.sixteenFrom50215024 pr md (by omega) h804488961
  by_cases h805537537 : p<805537537
  · exact Direction.sixteenFrom50280560 pr md (by omega) h805537537
  exact Direction.sixteenFrom50346096 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

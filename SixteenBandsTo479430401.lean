import SixteenQuartic29440112x65536
import SixteenQuartic29505648x65536
import SixteenQuartic29571184x65536
import SixteenQuartic29636720x65536
import SixteenQuartic29702256x65536
import SixteenQuartic29767792x65536
import SixteenQuartic29833328x65536
import SixteenQuartic29898864x65536
import SixteenBandsTo471041793
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo479430401 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<479430401) : Excludes 3274878739 p := by
  by_cases hd : p<471041793
  · exact sixteenTo471041793 pr md lo hd
  by_cases h472090369 : p<472090369
  · exact Direction.sixteenFrom29440112 pr md (by omega) h472090369
  by_cases h473138945 : p<473138945
  · exact Direction.sixteenFrom29505648 pr md (by omega) h473138945
  by_cases h474187521 : p<474187521
  · exact Direction.sixteenFrom29571184 pr md (by omega) h474187521
  by_cases h475236097 : p<475236097
  · exact Direction.sixteenFrom29636720 pr md (by omega) h475236097
  by_cases h476284673 : p<476284673
  · exact Direction.sixteenFrom29702256 pr md (by omega) h476284673
  by_cases h477333249 : p<477333249
  · exact Direction.sixteenFrom29767792 pr md (by omega) h477333249
  by_cases h478381825 : p<478381825
  · exact Direction.sixteenFrom29833328 pr md (by omega) h478381825
  exact Direction.sixteenFrom29898864 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

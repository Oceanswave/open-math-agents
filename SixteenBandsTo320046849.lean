import SixteenQuartic19478640x65536
import SixteenQuartic19544176x65536
import SixteenQuartic19609712x65536
import SixteenQuartic19675248x65536
import SixteenQuartic19740784x65536
import SixteenQuartic19806320x65536
import SixteenQuartic19871856x65536
import SixteenQuartic19937392x65536
import SixteenBandsTo311658241
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo320046849 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<320046849) : Excludes 3274878739 p := by
  by_cases hd : p<311658241
  · exact sixteenTo311658241 pr md lo hd
  by_cases h312706817 : p<312706817
  · exact Direction.sixteenFrom19478640 pr md (by omega) h312706817
  by_cases h313755393 : p<313755393
  · exact Direction.sixteenFrom19544176 pr md (by omega) h313755393
  by_cases h314803969 : p<314803969
  · exact Direction.sixteenFrom19609712 pr md (by omega) h314803969
  by_cases h315852545 : p<315852545
  · exact Direction.sixteenFrom19675248 pr md (by omega) h315852545
  by_cases h316901121 : p<316901121
  · exact Direction.sixteenFrom19740784 pr md (by omega) h316901121
  by_cases h317949697 : p<317949697
  · exact Direction.sixteenFrom19806320 pr md (by omega) h317949697
  by_cases h318998273 : p<318998273
  · exact Direction.sixteenFrom19871856 pr md (by omega) h318998273
  exact Direction.sixteenFrom19937392 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

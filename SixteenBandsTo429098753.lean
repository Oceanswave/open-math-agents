import SixteenQuartic26294384x65536
import SixteenQuartic26359920x65536
import SixteenQuartic26425456x65536
import SixteenQuartic26490992x65536
import SixteenQuartic26556528x65536
import SixteenQuartic26622064x65536
import SixteenQuartic26687600x65536
import SixteenQuartic26753136x65536
import SixteenBandsTo420710145
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo429098753 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<429098753) : Excludes 3274878739 p := by
  by_cases hd : p<420710145
  · exact sixteenTo420710145 pr md lo hd
  by_cases h421758721 : p<421758721
  · exact Direction.sixteenFrom26294384 pr md (by omega) h421758721
  by_cases h422807297 : p<422807297
  · exact Direction.sixteenFrom26359920 pr md (by omega) h422807297
  by_cases h423855873 : p<423855873
  · exact Direction.sixteenFrom26425456 pr md (by omega) h423855873
  by_cases h424904449 : p<424904449
  · exact Direction.sixteenFrom26490992 pr md (by omega) h424904449
  by_cases h425953025 : p<425953025
  · exact Direction.sixteenFrom26556528 pr md (by omega) h425953025
  by_cases h427001601 : p<427001601
  · exact Direction.sixteenFrom26622064 pr md (by omega) h427001601
  by_cases h428050177 : p<428050177
  · exact Direction.sixteenFrom26687600 pr md (by omega) h428050177
  exact Direction.sixteenFrom26753136 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

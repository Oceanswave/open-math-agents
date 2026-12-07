import SixteenQuartic23672944x65536
import SixteenQuartic23738480x65536
import SixteenQuartic23804016x65536
import SixteenQuartic23869552x65536
import SixteenQuartic23935088x65536
import SixteenQuartic24000624x65536
import SixteenQuartic24066160x65536
import SixteenQuartic24131696x65536
import SixteenBandsTo378767105
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo387155713 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<387155713) : Excludes 3274878739 p := by
  by_cases hd : p<378767105
  · exact sixteenTo378767105 pr md lo hd
  by_cases h379815681 : p<379815681
  · exact Direction.sixteenFrom23672944 pr md (by omega) h379815681
  by_cases h380864257 : p<380864257
  · exact Direction.sixteenFrom23738480 pr md (by omega) h380864257
  by_cases h381912833 : p<381912833
  · exact Direction.sixteenFrom23804016 pr md (by omega) h381912833
  by_cases h382961409 : p<382961409
  · exact Direction.sixteenFrom23869552 pr md (by omega) h382961409
  by_cases h384009985 : p<384009985
  · exact Direction.sixteenFrom23935088 pr md (by omega) h384009985
  by_cases h385058561 : p<385058561
  · exact Direction.sixteenFrom24000624 pr md (by omega) h385058561
  by_cases h386107137 : p<386107137
  · exact Direction.sixteenFrom24066160 pr md (by omega) h386107137
  exact Direction.sixteenFrom24131696 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

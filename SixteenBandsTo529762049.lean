import SixteenQuartic32585840x65536
import SixteenQuartic32651376x65536
import SixteenQuartic32716912x65536
import SixteenQuartic32782448x65536
import SixteenQuartic32847984x65536
import SixteenQuartic32913520x65536
import SixteenQuartic32979056x65536
import SixteenQuartic33044592x65536
import SixteenBandsTo521373441
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo529762049 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<529762049) : Excludes 3274878739 p := by
  by_cases hd : p<521373441
  · exact sixteenTo521373441 pr md lo hd
  by_cases h522422017 : p<522422017
  · exact Direction.sixteenFrom32585840 pr md (by omega) h522422017
  by_cases h523470593 : p<523470593
  · exact Direction.sixteenFrom32651376 pr md (by omega) h523470593
  by_cases h524519169 : p<524519169
  · exact Direction.sixteenFrom32716912 pr md (by omega) h524519169
  by_cases h525567745 : p<525567745
  · exact Direction.sixteenFrom32782448 pr md (by omega) h525567745
  by_cases h526616321 : p<526616321
  · exact Direction.sixteenFrom32847984 pr md (by omega) h526616321
  by_cases h527664897 : p<527664897
  · exact Direction.sixteenFrom32913520 pr md (by omega) h527664897
  by_cases h528713473 : p<528713473
  · exact Direction.sixteenFrom32979056 pr md (by omega) h528713473
  exact Direction.sixteenFrom33044592 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

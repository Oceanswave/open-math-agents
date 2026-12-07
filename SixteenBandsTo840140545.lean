import SixteenQuartic51984496x65536
import SixteenQuartic52050032x65536
import SixteenQuartic52115568x65536
import SixteenQuartic52181104x65536
import SixteenQuartic52246640x65536
import SixteenQuartic52312176x65536
import SixteenQuartic52377712x65536
import SixteenQuartic52443248x65536
import SixteenBandsTo831751937
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo840140545 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<840140545) : Excludes 3274878739 p := by
  by_cases hd : p<831751937
  · exact sixteenTo831751937 pr md lo hd
  by_cases h832800513 : p<832800513
  · exact Direction.sixteenFrom51984496 pr md (by omega) h832800513
  by_cases h833849089 : p<833849089
  · exact Direction.sixteenFrom52050032 pr md (by omega) h833849089
  by_cases h834897665 : p<834897665
  · exact Direction.sixteenFrom52115568 pr md (by omega) h834897665
  by_cases h835946241 : p<835946241
  · exact Direction.sixteenFrom52181104 pr md (by omega) h835946241
  by_cases h836994817 : p<836994817
  · exact Direction.sixteenFrom52246640 pr md (by omega) h836994817
  by_cases h838043393 : p<838043393
  · exact Direction.sixteenFrom52312176 pr md (by omega) h838043393
  by_cases h839091969 : p<839091969
  · exact Direction.sixteenFrom52377712 pr md (by omega) h839091969
  exact Direction.sixteenFrom52443248 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic16332912x65536
import SixteenQuartic16398448x65536
import SixteenQuartic16463984x65536
import SixteenQuartic16529520x65536
import SixteenQuartic16595056x65536
import SixteenQuartic16660592x65536
import SixteenQuartic16726128x65536
import SixteenQuartic16791664x65536
import SixteenBandsTo261326593
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo269715201 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<269715201) : Excludes 3274878739 p := by
  by_cases hd : p<261326593
  · exact sixteenTo261326593 pr md lo hd
  by_cases h262375169 : p<262375169
  · exact Direction.sixteenFrom16332912 pr md (by omega) h262375169
  by_cases h263423745 : p<263423745
  · exact Direction.sixteenFrom16398448 pr md (by omega) h263423745
  by_cases h264472321 : p<264472321
  · exact Direction.sixteenFrom16463984 pr md (by omega) h264472321
  by_cases h265520897 : p<265520897
  · exact Direction.sixteenFrom16529520 pr md (by omega) h265520897
  by_cases h266569473 : p<266569473
  · exact Direction.sixteenFrom16595056 pr md (by omega) h266569473
  by_cases h267618049 : p<267618049
  · exact Direction.sixteenFrom16660592 pr md (by omega) h267618049
  by_cases h268666625 : p<268666625
  · exact Direction.sixteenFrom16726128 pr md (by omega) h268666625
  exact Direction.sixteenFrom16791664 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

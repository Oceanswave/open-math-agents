import SixteenQuartic20527216x65536
import SixteenQuartic20592752x65536
import SixteenQuartic20658288x65536
import SixteenQuartic20723824x65536
import SixteenQuartic20789360x65536
import SixteenQuartic20854896x65536
import SixteenQuartic20920432x65536
import SixteenQuartic20985968x65536
import SixteenBandsTo328435457
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo336824065 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<336824065) : Excludes 3274878739 p := by
  by_cases hd : p<328435457
  · exact sixteenTo328435457 pr md lo hd
  by_cases h329484033 : p<329484033
  · exact Direction.sixteenFrom20527216 pr md (by omega) h329484033
  by_cases h330532609 : p<330532609
  · exact Direction.sixteenFrom20592752 pr md (by omega) h330532609
  by_cases h331581185 : p<331581185
  · exact Direction.sixteenFrom20658288 pr md (by omega) h331581185
  by_cases h332629761 : p<332629761
  · exact Direction.sixteenFrom20723824 pr md (by omega) h332629761
  by_cases h333678337 : p<333678337
  · exact Direction.sixteenFrom20789360 pr md (by omega) h333678337
  by_cases h334726913 : p<334726913
  · exact Direction.sixteenFrom20854896 pr md (by omega) h334726913
  by_cases h335775489 : p<335775489
  · exact Direction.sixteenFrom20920432 pr md (by omega) h335775489
  exact Direction.sixteenFrom20985968 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

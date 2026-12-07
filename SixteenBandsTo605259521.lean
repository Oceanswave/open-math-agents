import SixteenQuartic37304432x65536
import SixteenQuartic37369968x65536
import SixteenQuartic37435504x65536
import SixteenQuartic37501040x65536
import SixteenQuartic37566576x65536
import SixteenQuartic37632112x65536
import SixteenQuartic37697648x65536
import SixteenQuartic37763184x65536
import SixteenBandsTo596870913
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo605259521 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<605259521) : Excludes 3274878739 p := by
  by_cases hd : p<596870913
  · exact sixteenTo596870913 pr md lo hd
  by_cases h597919489 : p<597919489
  · exact Direction.sixteenFrom37304432 pr md (by omega) h597919489
  by_cases h598968065 : p<598968065
  · exact Direction.sixteenFrom37369968 pr md (by omega) h598968065
  by_cases h600016641 : p<600016641
  · exact Direction.sixteenFrom37435504 pr md (by omega) h600016641
  by_cases h601065217 : p<601065217
  · exact Direction.sixteenFrom37501040 pr md (by omega) h601065217
  by_cases h602113793 : p<602113793
  · exact Direction.sixteenFrom37566576 pr md (by omega) h602113793
  by_cases h603162369 : p<603162369
  · exact Direction.sixteenFrom37632112 pr md (by omega) h603162369
  by_cases h604210945 : p<604210945
  · exact Direction.sixteenFrom37697648 pr md (by omega) h604210945
  exact Direction.sixteenFrom37763184 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

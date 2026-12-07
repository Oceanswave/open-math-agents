import SixteenQuartic37828720x65536
import SixteenQuartic37894256x65536
import SixteenQuartic37959792x65536
import SixteenQuartic38025328x65536
import SixteenQuartic38090864x65536
import SixteenQuartic38156400x65536
import SixteenQuartic38221936x65536
import SixteenQuartic38287472x65536
import SixteenBandsTo605259521
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo613648129 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<613648129) : Excludes 3274878739 p := by
  by_cases hd : p<605259521
  · exact sixteenTo605259521 pr md lo hd
  by_cases h606308097 : p<606308097
  · exact Direction.sixteenFrom37828720 pr md (by omega) h606308097
  by_cases h607356673 : p<607356673
  · exact Direction.sixteenFrom37894256 pr md (by omega) h607356673
  by_cases h608405249 : p<608405249
  · exact Direction.sixteenFrom37959792 pr md (by omega) h608405249
  by_cases h609453825 : p<609453825
  · exact Direction.sixteenFrom38025328 pr md (by omega) h609453825
  by_cases h610502401 : p<610502401
  · exact Direction.sixteenFrom38090864 pr md (by omega) h610502401
  by_cases h611550977 : p<611550977
  · exact Direction.sixteenFrom38156400 pr md (by omega) h611550977
  by_cases h612599553 : p<612599553
  · exact Direction.sixteenFrom38221936 pr md (by omega) h612599553
  exact Direction.sixteenFrom38287472 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

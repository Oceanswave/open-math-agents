import SixteenQuartic30488688x65536
import SixteenQuartic30554224x65536
import SixteenQuartic30619760x65536
import SixteenQuartic30685296x65536
import SixteenQuartic30750832x65536
import SixteenQuartic30816368x65536
import SixteenQuartic30881904x65536
import SixteenQuartic30947440x65536
import SixteenBandsTo487819009
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo496207617 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<496207617) : Excludes 3274878739 p := by
  by_cases hd : p<487819009
  · exact sixteenTo487819009 pr md lo hd
  by_cases h488867585 : p<488867585
  · exact Direction.sixteenFrom30488688 pr md (by omega) h488867585
  by_cases h489916161 : p<489916161
  · exact Direction.sixteenFrom30554224 pr md (by omega) h489916161
  by_cases h490964737 : p<490964737
  · exact Direction.sixteenFrom30619760 pr md (by omega) h490964737
  by_cases h492013313 : p<492013313
  · exact Direction.sixteenFrom30685296 pr md (by omega) h492013313
  by_cases h493061889 : p<493061889
  · exact Direction.sixteenFrom30750832 pr md (by omega) h493061889
  by_cases h494110465 : p<494110465
  · exact Direction.sixteenFrom30816368 pr md (by omega) h494110465
  by_cases h495159041 : p<495159041
  · exact Direction.sixteenFrom30881904 pr md (by omega) h495159041
  exact Direction.sixteenFrom30947440 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

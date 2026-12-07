import SixteenQuartic18430064x65536
import SixteenQuartic18495600x65536
import SixteenQuartic18561136x65536
import SixteenQuartic18626672x65536
import SixteenQuartic18692208x65536
import SixteenQuartic18757744x65536
import SixteenQuartic18823280x65536
import SixteenQuartic18888816x65536
import SixteenBandsTo294881025
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo303269633 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<303269633) : Excludes 3274878739 p := by
  by_cases hd : p<294881025
  · exact sixteenTo294881025 pr md lo hd
  by_cases h295929601 : p<295929601
  · exact Direction.sixteenFrom18430064 pr md (by omega) h295929601
  by_cases h296978177 : p<296978177
  · exact Direction.sixteenFrom18495600 pr md (by omega) h296978177
  by_cases h298026753 : p<298026753
  · exact Direction.sixteenFrom18561136 pr md (by omega) h298026753
  by_cases h299075329 : p<299075329
  · exact Direction.sixteenFrom18626672 pr md (by omega) h299075329
  by_cases h300123905 : p<300123905
  · exact Direction.sixteenFrom18692208 pr md (by omega) h300123905
  by_cases h301172481 : p<301172481
  · exact Direction.sixteenFrom18757744 pr md (by omega) h301172481
  by_cases h302221057 : p<302221057
  · exact Direction.sixteenFrom18823280 pr md (by omega) h302221057
  exact Direction.sixteenFrom18888816 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

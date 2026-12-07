import SixteenQuartic38353008x65536
import SixteenQuartic38418544x65536
import SixteenQuartic38484080x65536
import SixteenQuartic38549616x65536
import SixteenQuartic38615152x65536
import SixteenQuartic38680688x65536
import SixteenQuartic38746224x65536
import SixteenQuartic38811760x65536
import SixteenBandsTo613648129
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo622036737 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<622036737) : Excludes 3274878739 p := by
  by_cases hd : p<613648129
  · exact sixteenTo613648129 pr md lo hd
  by_cases h614696705 : p<614696705
  · exact Direction.sixteenFrom38353008 pr md (by omega) h614696705
  by_cases h615745281 : p<615745281
  · exact Direction.sixteenFrom38418544 pr md (by omega) h615745281
  by_cases h616793857 : p<616793857
  · exact Direction.sixteenFrom38484080 pr md (by omega) h616793857
  by_cases h617842433 : p<617842433
  · exact Direction.sixteenFrom38549616 pr md (by omega) h617842433
  by_cases h618891009 : p<618891009
  · exact Direction.sixteenFrom38615152 pr md (by omega) h618891009
  by_cases h619939585 : p<619939585
  · exact Direction.sixteenFrom38680688 pr md (by omega) h619939585
  by_cases h620988161 : p<620988161
  · exact Direction.sixteenFrom38746224 pr md (by omega) h620988161
  exact Direction.sixteenFrom38811760 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

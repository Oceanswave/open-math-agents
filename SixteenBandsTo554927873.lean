import SixteenQuartic34158704x65536
import SixteenQuartic34224240x65536
import SixteenQuartic34289776x65536
import SixteenQuartic34355312x65536
import SixteenQuartic34420848x65536
import SixteenQuartic34486384x65536
import SixteenQuartic34551920x65536
import SixteenQuartic34617456x65536
import SixteenBandsTo546539265
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo554927873 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<554927873) : Excludes 3274878739 p := by
  by_cases hd : p<546539265
  · exact sixteenTo546539265 pr md lo hd
  by_cases h547587841 : p<547587841
  · exact Direction.sixteenFrom34158704 pr md (by omega) h547587841
  by_cases h548636417 : p<548636417
  · exact Direction.sixteenFrom34224240 pr md (by omega) h548636417
  by_cases h549684993 : p<549684993
  · exact Direction.sixteenFrom34289776 pr md (by omega) h549684993
  by_cases h550733569 : p<550733569
  · exact Direction.sixteenFrom34355312 pr md (by omega) h550733569
  by_cases h551782145 : p<551782145
  · exact Direction.sixteenFrom34420848 pr md (by omega) h551782145
  by_cases h552830721 : p<552830721
  · exact Direction.sixteenFrom34486384 pr md (by omega) h552830721
  by_cases h553879297 : p<553879297
  · exact Direction.sixteenFrom34551920 pr md (by omega) h553879297
  exact Direction.sixteenFrom34617456 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

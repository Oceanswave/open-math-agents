import SixteenQuartic4798576x65536
import SixteenQuartic4864112x65536
import SixteenQuartic4929648x65536
import SixteenQuartic4995184x65536
import SixteenQuartic5060720x65536
import SixteenQuartic5126256x65536
import SixteenQuartic5191792x65536
import SixteenQuartic5257328x65536
import SixteenBandsTo76777217
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo85165825 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<85165825) : Excludes 3274878739 p := by
  by_cases hd : p<76777217
  · exact sixteenTo76777217 pr md lo hd
  by_cases h77825793 : p<77825793
  · exact Direction.sixteenFrom4798576 pr md (by omega) h77825793
  by_cases h78874369 : p<78874369
  · exact Direction.sixteenFrom4864112 pr md (by omega) h78874369
  by_cases h79922945 : p<79922945
  · exact Direction.sixteenFrom4929648 pr md (by omega) h79922945
  by_cases h80971521 : p<80971521
  · exact Direction.sixteenFrom4995184 pr md (by omega) h80971521
  by_cases h82020097 : p<82020097
  · exact Direction.sixteenFrom5060720 pr md (by omega) h82020097
  by_cases h83068673 : p<83068673
  · exact Direction.sixteenFrom5126256 pr md (by omega) h83068673
  by_cases h84117249 : p<84117249
  · exact Direction.sixteenFrom5191792 pr md (by omega) h84117249
  exact Direction.sixteenFrom5257328 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

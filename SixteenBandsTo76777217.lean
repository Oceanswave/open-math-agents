import SixteenQuartic4274288x65536
import SixteenQuartic4339824x65536
import SixteenQuartic4405360x65536
import SixteenQuartic4470896x65536
import SixteenQuartic4536432x65536
import SixteenQuartic4601968x65536
import SixteenQuartic4667504x65536
import SixteenQuartic4733040x65536
import SixteenBandsTo68388609
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo76777217 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<76777217) : Excludes 3274878739 p := by
  by_cases hd : p<68388609
  · exact sixteenTo68388609 pr md lo hd
  by_cases h69437185 : p<69437185
  · exact Direction.sixteenFrom4274288 pr md (by omega) h69437185
  by_cases h70485761 : p<70485761
  · exact Direction.sixteenFrom4339824 pr md (by omega) h70485761
  by_cases h71534337 : p<71534337
  · exact Direction.sixteenFrom4405360 pr md (by omega) h71534337
  by_cases h72582913 : p<72582913
  · exact Direction.sixteenFrom4470896 pr md (by omega) h72582913
  by_cases h73631489 : p<73631489
  · exact Direction.sixteenFrom4536432 pr md (by omega) h73631489
  by_cases h74680065 : p<74680065
  · exact Direction.sixteenFrom4601968 pr md (by omega) h74680065
  by_cases h75728641 : p<75728641
  · exact Direction.sixteenFrom4667504 pr md (by omega) h75728641
  exact Direction.sixteenFrom4733040 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

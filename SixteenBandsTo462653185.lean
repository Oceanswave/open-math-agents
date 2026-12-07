import SixteenQuartic28391536x65536
import SixteenQuartic28457072x65536
import SixteenQuartic28522608x65536
import SixteenQuartic28588144x65536
import SixteenQuartic28653680x65536
import SixteenQuartic28719216x65536
import SixteenQuartic28784752x65536
import SixteenQuartic28850288x65536
import SixteenBandsTo454264577
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo462653185 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<462653185) : Excludes 3274878739 p := by
  by_cases hd : p<454264577
  · exact sixteenTo454264577 pr md lo hd
  by_cases h455313153 : p<455313153
  · exact Direction.sixteenFrom28391536 pr md (by omega) h455313153
  by_cases h456361729 : p<456361729
  · exact Direction.sixteenFrom28457072 pr md (by omega) h456361729
  by_cases h457410305 : p<457410305
  · exact Direction.sixteenFrom28522608 pr md (by omega) h457410305
  by_cases h458458881 : p<458458881
  · exact Direction.sixteenFrom28588144 pr md (by omega) h458458881
  by_cases h459507457 : p<459507457
  · exact Direction.sixteenFrom28653680 pr md (by omega) h459507457
  by_cases h460556033 : p<460556033
  · exact Direction.sixteenFrom28719216 pr md (by omega) h460556033
  by_cases h461604609 : p<461604609
  · exact Direction.sixteenFrom28784752 pr md (by omega) h461604609
  exact Direction.sixteenFrom28850288 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

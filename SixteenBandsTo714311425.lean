import SixteenQuartic44120176x65536
import SixteenQuartic44185712x65536
import SixteenQuartic44251248x65536
import SixteenQuartic44316784x65536
import SixteenQuartic44382320x65536
import SixteenQuartic44447856x65536
import SixteenQuartic44513392x65536
import SixteenQuartic44578928x65536
import SixteenBandsTo705922817
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo714311425 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<714311425) : Excludes 3274878739 p := by
  by_cases hd : p<705922817
  · exact sixteenTo705922817 pr md lo hd
  by_cases h706971393 : p<706971393
  · exact Direction.sixteenFrom44120176 pr md (by omega) h706971393
  by_cases h708019969 : p<708019969
  · exact Direction.sixteenFrom44185712 pr md (by omega) h708019969
  by_cases h709068545 : p<709068545
  · exact Direction.sixteenFrom44251248 pr md (by omega) h709068545
  by_cases h710117121 : p<710117121
  · exact Direction.sixteenFrom44316784 pr md (by omega) h710117121
  by_cases h711165697 : p<711165697
  · exact Direction.sixteenFrom44382320 pr md (by omega) h711165697
  by_cases h712214273 : p<712214273
  · exact Direction.sixteenFrom44447856 pr md (by omega) h712214273
  by_cases h713262849 : p<713262849
  · exact Direction.sixteenFrom44513392 pr md (by omega) h713262849
  exact Direction.sixteenFrom44578928 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

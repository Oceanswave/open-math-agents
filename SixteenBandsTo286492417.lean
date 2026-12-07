import SixteenQuartic17381488x65536
import SixteenQuartic17447024x65536
import SixteenQuartic17512560x65536
import SixteenQuartic17578096x65536
import SixteenQuartic17643632x65536
import SixteenQuartic17709168x65536
import SixteenQuartic17774704x65536
import SixteenQuartic17840240x65536
import SixteenBandsTo278103809
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo286492417 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<286492417) : Excludes 3274878739 p := by
  by_cases hd : p<278103809
  · exact sixteenTo278103809 pr md lo hd
  by_cases h279152385 : p<279152385
  · exact Direction.sixteenFrom17381488 pr md (by omega) h279152385
  by_cases h280200961 : p<280200961
  · exact Direction.sixteenFrom17447024 pr md (by omega) h280200961
  by_cases h281249537 : p<281249537
  · exact Direction.sixteenFrom17512560 pr md (by omega) h281249537
  by_cases h282298113 : p<282298113
  · exact Direction.sixteenFrom17578096 pr md (by omega) h282298113
  by_cases h283346689 : p<283346689
  · exact Direction.sixteenFrom17643632 pr md (by omega) h283346689
  by_cases h284395265 : p<284395265
  · exact Direction.sixteenFrom17709168 pr md (by omega) h284395265
  by_cases h285443841 : p<285443841
  · exact Direction.sixteenFrom17774704 pr md (by omega) h285443841
  exact Direction.sixteenFrom17840240 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

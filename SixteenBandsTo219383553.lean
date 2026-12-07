import SixteenQuartic13187184x65536
import SixteenQuartic13252720x65536
import SixteenQuartic13318256x65536
import SixteenQuartic13383792x65536
import SixteenQuartic13449328x65536
import SixteenQuartic13514864x65536
import SixteenQuartic13580400x65536
import SixteenQuartic13645936x65536
import SixteenBandsTo210994945
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo219383553 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<219383553) : Excludes 3274878739 p := by
  by_cases hd : p<210994945
  · exact sixteenTo210994945 pr md lo hd
  by_cases h212043521 : p<212043521
  · exact Direction.sixteenFrom13187184 pr md (by omega) h212043521
  by_cases h213092097 : p<213092097
  · exact Direction.sixteenFrom13252720 pr md (by omega) h213092097
  by_cases h214140673 : p<214140673
  · exact Direction.sixteenFrom13318256 pr md (by omega) h214140673
  by_cases h215189249 : p<215189249
  · exact Direction.sixteenFrom13383792 pr md (by omega) h215189249
  by_cases h216237825 : p<216237825
  · exact Direction.sixteenFrom13449328 pr md (by omega) h216237825
  by_cases h217286401 : p<217286401
  · exact Direction.sixteenFrom13514864 pr md (by omega) h217286401
  by_cases h218334977 : p<218334977
  · exact Direction.sixteenFrom13580400 pr md (by omega) h218334977
  exact Direction.sixteenFrom13645936 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

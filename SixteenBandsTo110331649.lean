import SixteenQuartic6371440x65536
import SixteenQuartic6436976x65536
import SixteenQuartic6502512x65536
import SixteenQuartic6568048x65536
import SixteenQuartic6633584x65536
import SixteenQuartic6699120x65536
import SixteenQuartic6764656x65536
import SixteenQuartic6830192x65536
import SixteenBandsTo101943041
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo110331649 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<110331649) : Excludes 3274878739 p := by
  by_cases hd : p<101943041
  · exact sixteenTo101943041 pr md lo hd
  by_cases h102991617 : p<102991617
  · exact Direction.sixteenFrom6371440 pr md (by omega) h102991617
  by_cases h104040193 : p<104040193
  · exact Direction.sixteenFrom6436976 pr md (by omega) h104040193
  by_cases h105088769 : p<105088769
  · exact Direction.sixteenFrom6502512 pr md (by omega) h105088769
  by_cases h106137345 : p<106137345
  · exact Direction.sixteenFrom6568048 pr md (by omega) h106137345
  by_cases h107185921 : p<107185921
  · exact Direction.sixteenFrom6633584 pr md (by omega) h107185921
  by_cases h108234497 : p<108234497
  · exact Direction.sixteenFrom6699120 pr md (by omega) h108234497
  by_cases h109283073 : p<109283073
  · exact Direction.sixteenFrom6764656 pr md (by omega) h109283073
  exact Direction.sixteenFrom6830192 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

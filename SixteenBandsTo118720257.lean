import SixteenQuartic6895728x65536
import SixteenQuartic6961264x65536
import SixteenQuartic7026800x65536
import SixteenQuartic7092336x65536
import SixteenQuartic7157872x65536
import SixteenQuartic7223408x65536
import SixteenQuartic7288944x65536
import SixteenQuartic7354480x65536
import SixteenBandsTo110331649
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo118720257 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<118720257) : Excludes 3274878739 p := by
  by_cases hd : p<110331649
  · exact sixteenTo110331649 pr md lo hd
  by_cases h111380225 : p<111380225
  · exact Direction.sixteenFrom6895728 pr md (by omega) h111380225
  by_cases h112428801 : p<112428801
  · exact Direction.sixteenFrom6961264 pr md (by omega) h112428801
  by_cases h113477377 : p<113477377
  · exact Direction.sixteenFrom7026800 pr md (by omega) h113477377
  by_cases h114525953 : p<114525953
  · exact Direction.sixteenFrom7092336 pr md (by omega) h114525953
  by_cases h115574529 : p<115574529
  · exact Direction.sixteenFrom7157872 pr md (by omega) h115574529
  by_cases h116623105 : p<116623105
  · exact Direction.sixteenFrom7223408 pr md (by omega) h116623105
  by_cases h117671681 : p<117671681
  · exact Direction.sixteenFrom7288944 pr md (by omega) h117671681
  exact Direction.sixteenFrom7354480 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

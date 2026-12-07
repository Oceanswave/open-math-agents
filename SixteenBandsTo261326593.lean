import SixteenQuartic15808624x65536
import SixteenQuartic15874160x65536
import SixteenQuartic15939696x65536
import SixteenQuartic16005232x65536
import SixteenQuartic16070768x65536
import SixteenQuartic16136304x65536
import SixteenQuartic16201840x65536
import SixteenQuartic16267376x65536
import SixteenBandsTo252937985
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo261326593 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<261326593) : Excludes 3274878739 p := by
  by_cases hd : p<252937985
  · exact sixteenTo252937985 pr md lo hd
  by_cases h253986561 : p<253986561
  · exact Direction.sixteenFrom15808624 pr md (by omega) h253986561
  by_cases h255035137 : p<255035137
  · exact Direction.sixteenFrom15874160 pr md (by omega) h255035137
  by_cases h256083713 : p<256083713
  · exact Direction.sixteenFrom15939696 pr md (by omega) h256083713
  by_cases h257132289 : p<257132289
  · exact Direction.sixteenFrom16005232 pr md (by omega) h257132289
  by_cases h258180865 : p<258180865
  · exact Direction.sixteenFrom16070768 pr md (by omega) h258180865
  by_cases h259229441 : p<259229441
  · exact Direction.sixteenFrom16136304 pr md (by omega) h259229441
  by_cases h260278017 : p<260278017
  · exact Direction.sixteenFrom16201840 pr md (by omega) h260278017
  exact Direction.sixteenFrom16267376 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

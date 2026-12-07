import SixteenQuartic23148656x65536
import SixteenQuartic23214192x65536
import SixteenQuartic23279728x65536
import SixteenQuartic23345264x65536
import SixteenQuartic23410800x65536
import SixteenQuartic23476336x65536
import SixteenQuartic23541872x65536
import SixteenQuartic23607408x65536
import SixteenBandsTo370378497
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo378767105 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<378767105) : Excludes 3274878739 p := by
  by_cases hd : p<370378497
  · exact sixteenTo370378497 pr md lo hd
  by_cases h371427073 : p<371427073
  · exact Direction.sixteenFrom23148656 pr md (by omega) h371427073
  by_cases h372475649 : p<372475649
  · exact Direction.sixteenFrom23214192 pr md (by omega) h372475649
  by_cases h373524225 : p<373524225
  · exact Direction.sixteenFrom23279728 pr md (by omega) h373524225
  by_cases h374572801 : p<374572801
  · exact Direction.sixteenFrom23345264 pr md (by omega) h374572801
  by_cases h375621377 : p<375621377
  · exact Direction.sixteenFrom23410800 pr md (by omega) h375621377
  by_cases h376669953 : p<376669953
  · exact Direction.sixteenFrom23476336 pr md (by omega) h376669953
  by_cases h377718529 : p<377718529
  · exact Direction.sixteenFrom23541872 pr md (by omega) h377718529
  exact Direction.sixteenFrom23607408 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

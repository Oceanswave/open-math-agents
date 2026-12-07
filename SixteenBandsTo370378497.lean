import SixteenQuartic22624368x65536
import SixteenQuartic22689904x65536
import SixteenQuartic22755440x65536
import SixteenQuartic22820976x65536
import SixteenQuartic22886512x65536
import SixteenQuartic22952048x65536
import SixteenQuartic23017584x65536
import SixteenQuartic23083120x65536
import SixteenBandsTo361989889
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo370378497 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<370378497) : Excludes 3274878739 p := by
  by_cases hd : p<361989889
  · exact sixteenTo361989889 pr md lo hd
  by_cases h363038465 : p<363038465
  · exact Direction.sixteenFrom22624368 pr md (by omega) h363038465
  by_cases h364087041 : p<364087041
  · exact Direction.sixteenFrom22689904 pr md (by omega) h364087041
  by_cases h365135617 : p<365135617
  · exact Direction.sixteenFrom22755440 pr md (by omega) h365135617
  by_cases h366184193 : p<366184193
  · exact Direction.sixteenFrom22820976 pr md (by omega) h366184193
  by_cases h367232769 : p<367232769
  · exact Direction.sixteenFrom22886512 pr md (by omega) h367232769
  by_cases h368281345 : p<368281345
  · exact Direction.sixteenFrom22952048 pr md (by omega) h368281345
  by_cases h369329921 : p<369329921
  · exact Direction.sixteenFrom23017584 pr md (by omega) h369329921
  exact Direction.sixteenFrom23083120 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

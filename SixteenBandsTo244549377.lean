import SixteenQuartic14760048x65536
import SixteenQuartic14825584x65536
import SixteenQuartic14891120x65536
import SixteenQuartic14956656x65536
import SixteenQuartic15022192x65536
import SixteenQuartic15087728x65536
import SixteenQuartic15153264x65536
import SixteenQuartic15218800x65536
import SixteenBandsTo236160769
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo244549377 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<244549377) : Excludes 3274878739 p := by
  by_cases hd : p<236160769
  · exact sixteenTo236160769 pr md lo hd
  by_cases h237209345 : p<237209345
  · exact Direction.sixteenFrom14760048 pr md (by omega) h237209345
  by_cases h238257921 : p<238257921
  · exact Direction.sixteenFrom14825584 pr md (by omega) h238257921
  by_cases h239306497 : p<239306497
  · exact Direction.sixteenFrom14891120 pr md (by omega) h239306497
  by_cases h240355073 : p<240355073
  · exact Direction.sixteenFrom14956656 pr md (by omega) h240355073
  by_cases h241403649 : p<241403649
  · exact Direction.sixteenFrom15022192 pr md (by omega) h241403649
  by_cases h242452225 : p<242452225
  · exact Direction.sixteenFrom15087728 pr md (by omega) h242452225
  by_cases h243500801 : p<243500801
  · exact Direction.sixteenFrom15153264 pr md (by omega) h243500801
  exact Direction.sixteenFrom15218800 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

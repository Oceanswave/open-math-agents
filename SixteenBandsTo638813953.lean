import SixteenQuartic39401584x65536
import SixteenQuartic39467120x65536
import SixteenQuartic39532656x65536
import SixteenQuartic39598192x65536
import SixteenQuartic39663728x65536
import SixteenQuartic39729264x65536
import SixteenQuartic39794800x65536
import SixteenQuartic39860336x65536
import SixteenBandsTo630425345
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo638813953 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<638813953) : Excludes 3274878739 p := by
  by_cases hd : p<630425345
  · exact sixteenTo630425345 pr md lo hd
  by_cases h631473921 : p<631473921
  · exact Direction.sixteenFrom39401584 pr md (by omega) h631473921
  by_cases h632522497 : p<632522497
  · exact Direction.sixteenFrom39467120 pr md (by omega) h632522497
  by_cases h633571073 : p<633571073
  · exact Direction.sixteenFrom39532656 pr md (by omega) h633571073
  by_cases h634619649 : p<634619649
  · exact Direction.sixteenFrom39598192 pr md (by omega) h634619649
  by_cases h635668225 : p<635668225
  · exact Direction.sixteenFrom39663728 pr md (by omega) h635668225
  by_cases h636716801 : p<636716801
  · exact Direction.sixteenFrom39729264 pr md (by omega) h636716801
  by_cases h637765377 : p<637765377
  · exact Direction.sixteenFrom39794800 pr md (by omega) h637765377
  exact Direction.sixteenFrom39860336 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic24197232x65536
import SixteenQuartic24262768x65536
import SixteenQuartic24328304x65536
import SixteenQuartic24393840x65536
import SixteenQuartic24459376x65536
import SixteenQuartic24524912x65536
import SixteenQuartic24590448x65536
import SixteenQuartic24655984x65536
import SixteenBandsTo387155713
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo395544321 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<395544321) : Excludes 3274878739 p := by
  by_cases hd : p<387155713
  · exact sixteenTo387155713 pr md lo hd
  by_cases h388204289 : p<388204289
  · exact Direction.sixteenFrom24197232 pr md (by omega) h388204289
  by_cases h389252865 : p<389252865
  · exact Direction.sixteenFrom24262768 pr md (by omega) h389252865
  by_cases h390301441 : p<390301441
  · exact Direction.sixteenFrom24328304 pr md (by omega) h390301441
  by_cases h391350017 : p<391350017
  · exact Direction.sixteenFrom24393840 pr md (by omega) h391350017
  by_cases h392398593 : p<392398593
  · exact Direction.sixteenFrom24459376 pr md (by omega) h392398593
  by_cases h393447169 : p<393447169
  · exact Direction.sixteenFrom24524912 pr md (by omega) h393447169
  by_cases h394495745 : p<394495745
  · exact Direction.sixteenFrom24590448 pr md (by omega) h394495745
  exact Direction.sixteenFrom24655984 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

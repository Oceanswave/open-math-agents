import SixteenQuartic50411632x65536
import SixteenQuartic50477168x65536
import SixteenQuartic50542704x65536
import SixteenQuartic50608240x65536
import SixteenQuartic50673776x65536
import SixteenQuartic50739312x65536
import SixteenQuartic50804848x65536
import SixteenQuartic50870384x65536
import SixteenBandsTo806586113
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo814974721 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<814974721) : Excludes 3274878739 p := by
  by_cases hd : p<806586113
  · exact sixteenTo806586113 pr md lo hd
  by_cases h807634689 : p<807634689
  · exact Direction.sixteenFrom50411632 pr md (by omega) h807634689
  by_cases h808683265 : p<808683265
  · exact Direction.sixteenFrom50477168 pr md (by omega) h808683265
  by_cases h809731841 : p<809731841
  · exact Direction.sixteenFrom50542704 pr md (by omega) h809731841
  by_cases h810780417 : p<810780417
  · exact Direction.sixteenFrom50608240 pr md (by omega) h810780417
  by_cases h811828993 : p<811828993
  · exact Direction.sixteenFrom50673776 pr md (by omega) h811828993
  by_cases h812877569 : p<812877569
  · exact Direction.sixteenFrom50739312 pr md (by omega) h812877569
  by_cases h813926145 : p<813926145
  · exact Direction.sixteenFrom50804848 pr md (by omega) h813926145
  exact Direction.sixteenFrom50870384 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

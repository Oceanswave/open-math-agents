import SixteenQuartic48314480x65536
import SixteenQuartic48380016x65536
import SixteenQuartic48445552x65536
import SixteenQuartic48511088x65536
import SixteenQuartic48576624x65536
import SixteenQuartic48642160x65536
import SixteenQuartic48707696x65536
import SixteenQuartic48773232x65536
import SixteenBandsTo773031681
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo781420289 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<781420289) : Excludes 3274878739 p := by
  by_cases hd : p<773031681
  · exact sixteenTo773031681 pr md lo hd
  by_cases h774080257 : p<774080257
  · exact Direction.sixteenFrom48314480 pr md (by omega) h774080257
  by_cases h775128833 : p<775128833
  · exact Direction.sixteenFrom48380016 pr md (by omega) h775128833
  by_cases h776177409 : p<776177409
  · exact Direction.sixteenFrom48445552 pr md (by omega) h776177409
  by_cases h777225985 : p<777225985
  · exact Direction.sixteenFrom48511088 pr md (by omega) h777225985
  by_cases h778274561 : p<778274561
  · exact Direction.sixteenFrom48576624 pr md (by omega) h778274561
  by_cases h779323137 : p<779323137
  · exact Direction.sixteenFrom48642160 pr md (by omega) h779323137
  by_cases h780371713 : p<780371713
  · exact Direction.sixteenFrom48707696 pr md (by omega) h780371713
  exact Direction.sixteenFrom48773232 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

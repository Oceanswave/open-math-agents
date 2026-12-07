import SixteenQuartic39925872x65536
import SixteenQuartic39991408x65536
import SixteenQuartic40056944x65536
import SixteenQuartic40122480x65536
import SixteenQuartic40188016x65536
import SixteenQuartic40253552x65536
import SixteenQuartic40319088x65536
import SixteenQuartic40384624x65536
import SixteenBandsTo638813953
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo647202561 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<647202561) : Excludes 3274878739 p := by
  by_cases hd : p<638813953
  · exact sixteenTo638813953 pr md lo hd
  by_cases h639862529 : p<639862529
  · exact Direction.sixteenFrom39925872 pr md (by omega) h639862529
  by_cases h640911105 : p<640911105
  · exact Direction.sixteenFrom39991408 pr md (by omega) h640911105
  by_cases h641959681 : p<641959681
  · exact Direction.sixteenFrom40056944 pr md (by omega) h641959681
  by_cases h643008257 : p<643008257
  · exact Direction.sixteenFrom40122480 pr md (by omega) h643008257
  by_cases h644056833 : p<644056833
  · exact Direction.sixteenFrom40188016 pr md (by omega) h644056833
  by_cases h645105409 : p<645105409
  · exact Direction.sixteenFrom40253552 pr md (by omega) h645105409
  by_cases h646153985 : p<646153985
  · exact Direction.sixteenFrom40319088 pr md (by omega) h646153985
  exact Direction.sixteenFrom40384624 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

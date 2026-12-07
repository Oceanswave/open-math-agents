import SixteenQuartic7420016x65536
import SixteenQuartic7485552x65536
import SixteenQuartic7551088x65536
import SixteenQuartic7616624x65536
import SixteenQuartic7682160x65536
import SixteenQuartic7747696x65536
import SixteenQuartic7813232x65536
import SixteenQuartic7878768x65536
import SixteenBandsTo118720257
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo127108865 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<127108865) : Excludes 3274878739 p := by
  by_cases hd : p<118720257
  · exact sixteenTo118720257 pr md lo hd
  by_cases h119768833 : p<119768833
  · exact Direction.sixteenFrom7420016 pr md (by omega) h119768833
  by_cases h120817409 : p<120817409
  · exact Direction.sixteenFrom7485552 pr md (by omega) h120817409
  by_cases h121865985 : p<121865985
  · exact Direction.sixteenFrom7551088 pr md (by omega) h121865985
  by_cases h122914561 : p<122914561
  · exact Direction.sixteenFrom7616624 pr md (by omega) h122914561
  by_cases h123963137 : p<123963137
  · exact Direction.sixteenFrom7682160 pr md (by omega) h123963137
  by_cases h125011713 : p<125011713
  · exact Direction.sixteenFrom7747696 pr md (by omega) h125011713
  by_cases h126060289 : p<126060289
  · exact Direction.sixteenFrom7813232 pr md (by omega) h126060289
  exact Direction.sixteenFrom7878768 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

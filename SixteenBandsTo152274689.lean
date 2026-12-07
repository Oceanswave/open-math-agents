import SixteenQuartic8992880x65536
import SixteenQuartic9058416x65536
import SixteenQuartic9123952x65536
import SixteenQuartic9189488x65536
import SixteenQuartic9255024x65536
import SixteenQuartic9320560x65536
import SixteenQuartic9386096x65536
import SixteenQuartic9451632x65536
import SixteenBandsTo143886081
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo152274689 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<152274689) : Excludes 3274878739 p := by
  by_cases hd : p<143886081
  · exact sixteenTo143886081 pr md lo hd
  by_cases h144934657 : p<144934657
  · exact Direction.sixteenFrom8992880 pr md (by omega) h144934657
  by_cases h145983233 : p<145983233
  · exact Direction.sixteenFrom9058416 pr md (by omega) h145983233
  by_cases h147031809 : p<147031809
  · exact Direction.sixteenFrom9123952 pr md (by omega) h147031809
  by_cases h148080385 : p<148080385
  · exact Direction.sixteenFrom9189488 pr md (by omega) h148080385
  by_cases h149128961 : p<149128961
  · exact Direction.sixteenFrom9255024 pr md (by omega) h149128961
  by_cases h150177537 : p<150177537
  · exact Direction.sixteenFrom9320560 pr md (by omega) h150177537
  by_cases h151226113 : p<151226113
  · exact Direction.sixteenFrom9386096 pr md (by omega) h151226113
  exact Direction.sixteenFrom9451632 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

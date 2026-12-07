import SixteenQuartic32061552x65536
import SixteenQuartic32127088x65536
import SixteenQuartic32192624x65536
import SixteenQuartic32258160x65536
import SixteenQuartic32323696x65536
import SixteenQuartic32389232x65536
import SixteenQuartic32454768x65536
import SixteenQuartic32520304x65536
import SixteenBandsTo512984833
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo521373441 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<521373441) : Excludes 3274878739 p := by
  by_cases hd : p<512984833
  · exact sixteenTo512984833 pr md lo hd
  by_cases h514033409 : p<514033409
  · exact Direction.sixteenFrom32061552 pr md (by omega) h514033409
  by_cases h515081985 : p<515081985
  · exact Direction.sixteenFrom32127088 pr md (by omega) h515081985
  by_cases h516130561 : p<516130561
  · exact Direction.sixteenFrom32192624 pr md (by omega) h516130561
  by_cases h517179137 : p<517179137
  · exact Direction.sixteenFrom32258160 pr md (by omega) h517179137
  by_cases h518227713 : p<518227713
  · exact Direction.sixteenFrom32323696 pr md (by omega) h518227713
  by_cases h519276289 : p<519276289
  · exact Direction.sixteenFrom32389232 pr md (by omega) h519276289
  by_cases h520324865 : p<520324865
  · exact Direction.sixteenFrom32454768 pr md (by omega) h520324865
  exact Direction.sixteenFrom32520304 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

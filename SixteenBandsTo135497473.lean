import SixteenQuartic7944304x65536
import SixteenQuartic8009840x65536
import SixteenQuartic8075376x65536
import SixteenQuartic8140912x65536
import SixteenQuartic8206448x65536
import SixteenQuartic8271984x65536
import SixteenQuartic8337520x65536
import SixteenQuartic8403056x65536
import SixteenBandsTo127108865
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo135497473 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<135497473) : Excludes 3274878739 p := by
  by_cases hd : p<127108865
  · exact sixteenTo127108865 pr md lo hd
  by_cases h128157441 : p<128157441
  · exact Direction.sixteenFrom7944304 pr md (by omega) h128157441
  by_cases h129206017 : p<129206017
  · exact Direction.sixteenFrom8009840 pr md (by omega) h129206017
  by_cases h130254593 : p<130254593
  · exact Direction.sixteenFrom8075376 pr md (by omega) h130254593
  by_cases h131303169 : p<131303169
  · exact Direction.sixteenFrom8140912 pr md (by omega) h131303169
  by_cases h132351745 : p<132351745
  · exact Direction.sixteenFrom8206448 pr md (by omega) h132351745
  by_cases h133400321 : p<133400321
  · exact Direction.sixteenFrom8271984 pr md (by omega) h133400321
  by_cases h134448897 : p<134448897
  · exact Direction.sixteenFrom8337520 pr md (by omega) h134448897
  exact Direction.sixteenFrom8403056 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic55130224x65536
import SixteenQuartic55195760x65536
import SixteenQuartic55261296x65536
import SixteenQuartic55326832x65536
import SixteenQuartic55392368x65536
import SixteenQuartic55457904x65536
import SixteenQuartic55523440x65536
import SixteenQuartic55588976x65536
import SixteenBandsTo882083585
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo890472193 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<890472193) : Excludes 3274878739 p := by
  by_cases hd : p<882083585
  · exact sixteenTo882083585 pr md lo hd
  by_cases h883132161 : p<883132161
  · exact Direction.sixteenFrom55130224 pr md (by omega) h883132161
  by_cases h884180737 : p<884180737
  · exact Direction.sixteenFrom55195760 pr md (by omega) h884180737
  by_cases h885229313 : p<885229313
  · exact Direction.sixteenFrom55261296 pr md (by omega) h885229313
  by_cases h886277889 : p<886277889
  · exact Direction.sixteenFrom55326832 pr md (by omega) h886277889
  by_cases h887326465 : p<887326465
  · exact Direction.sixteenFrom55392368 pr md (by omega) h887326465
  by_cases h888375041 : p<888375041
  · exact Direction.sixteenFrom55457904 pr md (by omega) h888375041
  by_cases h889423617 : p<889423617
  · exact Direction.sixteenFrom55523440 pr md (by omega) h889423617
  exact Direction.sixteenFrom55588976 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

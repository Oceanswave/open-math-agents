import SixteenQuartic36780144x65536
import SixteenQuartic36845680x65536
import SixteenQuartic36911216x65536
import SixteenQuartic36976752x65536
import SixteenQuartic37042288x65536
import SixteenQuartic37107824x65536
import SixteenQuartic37173360x65536
import SixteenQuartic37238896x65536
import SixteenBandsTo588482305
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo596870913 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<596870913) : Excludes 3274878739 p := by
  by_cases hd : p<588482305
  · exact sixteenTo588482305 pr md lo hd
  by_cases h589530881 : p<589530881
  · exact Direction.sixteenFrom36780144 pr md (by omega) h589530881
  by_cases h590579457 : p<590579457
  · exact Direction.sixteenFrom36845680 pr md (by omega) h590579457
  by_cases h591628033 : p<591628033
  · exact Direction.sixteenFrom36911216 pr md (by omega) h591628033
  by_cases h592676609 : p<592676609
  · exact Direction.sixteenFrom36976752 pr md (by omega) h592676609
  by_cases h593725185 : p<593725185
  · exact Direction.sixteenFrom37042288 pr md (by omega) h593725185
  by_cases h594773761 : p<594773761
  · exact Direction.sixteenFrom37107824 pr md (by omega) h594773761
  by_cases h595822337 : p<595822337
  · exact Direction.sixteenFrom37173360 pr md (by omega) h595822337
  exact Direction.sixteenFrom37238896 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

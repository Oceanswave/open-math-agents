import SixteenQuartic50935920x65536
import SixteenQuartic51001456x65536
import SixteenQuartic51066992x65536
import SixteenQuartic51132528x65536
import SixteenQuartic51198064x65536
import SixteenQuartic51263600x65536
import SixteenQuartic51329136x65536
import SixteenQuartic51394672x65536
import SixteenBandsTo814974721
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo823363329 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<823363329) : Excludes 3274878739 p := by
  by_cases hd : p<814974721
  · exact sixteenTo814974721 pr md lo hd
  by_cases h816023297 : p<816023297
  · exact Direction.sixteenFrom50935920 pr md (by omega) h816023297
  by_cases h817071873 : p<817071873
  · exact Direction.sixteenFrom51001456 pr md (by omega) h817071873
  by_cases h818120449 : p<818120449
  · exact Direction.sixteenFrom51066992 pr md (by omega) h818120449
  by_cases h819169025 : p<819169025
  · exact Direction.sixteenFrom51132528 pr md (by omega) h819169025
  by_cases h820217601 : p<820217601
  · exact Direction.sixteenFrom51198064 pr md (by omega) h820217601
  by_cases h821266177 : p<821266177
  · exact Direction.sixteenFrom51263600 pr md (by omega) h821266177
  by_cases h822314753 : p<822314753
  · exact Direction.sixteenFrom51329136 pr md (by omega) h822314753
  exact Direction.sixteenFrom51394672 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

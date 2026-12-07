import SixteenQuartic28915824x65536
import SixteenQuartic28981360x65536
import SixteenQuartic29046896x65536
import SixteenQuartic29112432x65536
import SixteenQuartic29177968x65536
import SixteenQuartic29243504x65536
import SixteenQuartic29309040x65536
import SixteenQuartic29374576x65536
import SixteenBandsTo462653185
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo471041793 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<471041793) : Excludes 3274878739 p := by
  by_cases hd : p<462653185
  · exact sixteenTo462653185 pr md lo hd
  by_cases h463701761 : p<463701761
  · exact Direction.sixteenFrom28915824 pr md (by omega) h463701761
  by_cases h464750337 : p<464750337
  · exact Direction.sixteenFrom28981360 pr md (by omega) h464750337
  by_cases h465798913 : p<465798913
  · exact Direction.sixteenFrom29046896 pr md (by omega) h465798913
  by_cases h466847489 : p<466847489
  · exact Direction.sixteenFrom29112432 pr md (by omega) h466847489
  by_cases h467896065 : p<467896065
  · exact Direction.sixteenFrom29177968 pr md (by omega) h467896065
  by_cases h468944641 : p<468944641
  · exact Direction.sixteenFrom29243504 pr md (by omega) h468944641
  by_cases h469993217 : p<469993217
  · exact Direction.sixteenFrom29309040 pr md (by omega) h469993217
  exact Direction.sixteenFrom29374576 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

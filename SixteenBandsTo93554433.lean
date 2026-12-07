import SixteenQuartic5322864x65536
import SixteenQuartic5388400x65536
import SixteenQuartic5453936x65536
import SixteenQuartic5519472x65536
import SixteenQuartic5585008x65536
import SixteenQuartic5650544x65536
import SixteenQuartic5716080x65536
import SixteenQuartic5781616x65536
import SixteenBandsTo85165825
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo93554433 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<93554433) : Excludes 3274878739 p := by
  by_cases hd : p<85165825
  · exact sixteenTo85165825 pr md lo hd
  by_cases h86214401 : p<86214401
  · exact Direction.sixteenFrom5322864 pr md (by omega) h86214401
  by_cases h87262977 : p<87262977
  · exact Direction.sixteenFrom5388400 pr md (by omega) h87262977
  by_cases h88311553 : p<88311553
  · exact Direction.sixteenFrom5453936 pr md (by omega) h88311553
  by_cases h89360129 : p<89360129
  · exact Direction.sixteenFrom5519472 pr md (by omega) h89360129
  by_cases h90408705 : p<90408705
  · exact Direction.sixteenFrom5585008 pr md (by omega) h90408705
  by_cases h91457281 : p<91457281
  · exact Direction.sixteenFrom5650544 pr md (by omega) h91457281
  by_cases h92505857 : p<92505857
  · exact Direction.sixteenFrom5716080 pr md (by omega) h92505857
  exact Direction.sixteenFrom5781616 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound

import SixteenQuartic9517168x65536
import SixteenQuartic9582704x65536
import SixteenQuartic9648240x65536
import SixteenQuartic9713776x65536
import SixteenQuartic9779312x65536
import SixteenQuartic9844848x65536
import SixteenQuartic9910384x65536
import SixteenQuartic9975920x65536
import SixteenBandsTo152274689
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo160663297 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<160663297) : Excludes 3274878739 p := by
  by_cases hd : p<152274689
  · exact sixteenTo152274689 pr md lo hd
  by_cases h153323265 : p<153323265
  · exact Direction.sixteenFrom9517168 pr md (by omega) h153323265
  by_cases h154371841 : p<154371841
  · exact Direction.sixteenFrom9582704 pr md (by omega) h154371841
  by_cases h155420417 : p<155420417
  · exact Direction.sixteenFrom9648240 pr md (by omega) h155420417
  by_cases h156468993 : p<156468993
  · exact Direction.sixteenFrom9713776 pr md (by omega) h156468993
  by_cases h157517569 : p<157517569
  · exact Direction.sixteenFrom9779312 pr md (by omega) h157517569
  by_cases h158566145 : p<158566145
  · exact Direction.sixteenFrom9844848 pr md (by omega) h158566145
  by_cases h159614721 : p<159614721
  · exact Direction.sixteenFrom9910384 pr md (by omega) h159614721
  exact Direction.sixteenFrom9975920 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
